#!/usr/bin/env python3
"""Check the supplemental evidence, reconstruct the separate Lean 4.36 source tree."""
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT/'reviews/source'
EXT = ROOT/'reviews/external'
PORT = ROOT/'reviews/lean436'
ORIGINAL = '83494df9dbe0fab953611325134eb40f83e8868753c2685532617c3892292077'
MIGRATED = '16623b75c0759a06f8d0027659a0bf482d6f62b8fbfbb0147d0ffb84e70e8817'
PATCH = 'dd0ad3aea179db12df9c0f1b122199f70371301df43bbad2edf81563492bab43'
AXIOMS = {'Classical.choice','Quot.sound','propext'}


def check(ok, label):
    if not ok:
        raise SystemExit('FAIL '+str(label))


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(path):
    entries={}
    for line in path.read_text(encoding='utf-8').splitlines():
        h,name=line.split('  ',1)
        check(name not in entries and re.fullmatch('[0-9a-f]{64}',h),name)
        entries[name]=h
    return entries


def source_check():
    prior=json.loads((ROOT/'reviews/fresh/replay.json').read_bytes())
    obj=inventory(OLD/'source.sha256')
    libs=inventory(OLD/'libraries.sha256')
    check(len(obj)==931 and obj=={k+'.olean':h for k,h in prior['local_olean_sha256'].items()},
          'project cross-build')
    check(len(libs)==2016 and libs==prior['external_olean_sha256'],'external cross-build')
    info=json.loads((OLD/'artifacts.json').read_bytes())
    check(info['project']=={'lean_objects':931,'manifest':ORIGINAL},'source revision')
    pkgs=json.loads((ROOT/'lean/lake-manifest.json').read_bytes())['packages']
    check(len(pkgs)==9 and all(info[p['name']]['commit']==p['rev'] for p in pkgs),'lockfile')
    check(sum(info[p['name']]['lean_objects'] for p in pkgs)==2016,'library inventory')
    s=(OLD/'cleanlake.log').read_text(encoding='utf-8')
    check('Resumed the interrupted source build' in s and s.rstrip().endswith('Build completed successfully.'),
          'source build transcript')
    bridge=(OLD/'bridge.log').read_text(encoding='utf-8')
    for root in ('Verify26.confirm','Furedi.furedi','Furedi.optimal','Furedi.labeled'):
        check("'"+root+"' depends on axioms:" in bridge,root)
    print('PASS 931 project and 2,016 external object hashes match the separate build.')


def exported():
    cfg=json.loads((EXT/'phase26.config').read_bytes())
    info=json.loads((EXT/'phase26.checks.json').read_bytes())
    check(cfg['unpermitted_axiom_hard_error'] and set(cfg['permitted_axioms'])==AXIOMS,'axiom policy')
    check(cfg['export_file_path']==info['export']=='phase26.ndjson' and not cfg['use_stdin'],'export file')
    check(cfg['pp_declars']==info['entries'] and len(set(info['entries']))==9,'selected statements')
    check(inventory(EXT/'phase26.sha256')=={info['export']:info['sha256']},'export hash')
    summary=(EXT/'export.log').read_text(encoding='utf-8')
    check('36449 safe entries in 930 modules' in summary and 'Exported 64821 names' in summary and
          f"phase26.ndjson {info['size']} {info['sha256']}" in summary,'export counts')
    check('nanoda_bin' in info['checks'],'missing Nanoda report')
    for name,e in info['checks'].items():
        check(name in ('nanoda_bin','leanchecker','leanchecker-paranoid') and
              e['log']=='phase26.'+name+'.log' and e['exit']==0,name)
        log=EXT/e['log']
        check(sha(log)==e['log_sha256'],log)
        txt=log.read_text(encoding='utf-8')
        if name=='nanoda_bin':
            check(txt.rstrip().endswith('Checked 64821 declarations with no errors'),name)
            check(all('theorem '+n+' ' in txt or 'theorem '+n+'.' in txt for n in info['entries']),name)
            check(set(re.findall(r'^axiom ([\w.]+?)(?:\.\{|\s)',txt,re.M))==AXIOMS,'reported axioms')
        else:
            check('kernel accepts the solution' in txt,name)
        print('PASS archived check',name)


def port(directory):
    check(sha(ROOT/'CODE.sha256')==ORIGINAL and sha(PORT/'CODE.sha256')==MIGRATED,'source manifests')
    check(sha(PORT/'changes.patch')==PATCH,'migration patch')
    original=inventory(ROOT/'CODE.sha256')
    updated=inventory(PORT/'CODE.sha256')
    check(len(original)==len(updated)==934,'source count')
    changes=(PORT/'migration.tsv').read_text(encoding='utf-8').splitlines()[1:]
    rows=[line.split('\t') for line in changes]
    common=set(original)&set(updated)
    check(len(rows)==len(common)==933 and {'lean/'+x[0] for x in rows}==common,'common file list')
    check(all(original['lean/'+k]==a and updated['lean/'+k]==b for k,a,b in rows),'migration ledger')
    check(sum(a!=b for k,a,b in rows if k.endswith('.lean'))==219,'port size')
    check(set(original)-common=={'lean/ProofAudit.lean'} and
          set(updated)-common=={'lean/Independent.lean'},'independent statement module')
    directory.mkdir(exist_ok=False)
    dest=directory/'lean'
    dest.mkdir()
    for name,h in original.items():
        file=ROOT/name
        check(file.parent==ROOT/'lean' and not file.is_symlink() and sha(file)==h,name)
        if name in common:
            shutil.copyfile(file,directory/name)
    shutil.copyfile(OLD/'Statement26.lean',dest/'Independent.lean')
    # Apply only to temporary, verified copies. Exclude any ambient repository.
    variables={k:v for k,v in os.environ.items() if not k.startswith('GIT_')}
    variables['GIT_CEILING_DIRECTORIES']=str(directory.parent)
    subprocess.run(['git','apply','--no-index','--whitespace=nowarn',str(PORT/'changes.patch')],
                   cwd=directory,env=variables,check=True)
    check({'lean/'+p.name:sha(p) for p in dest.iterdir() if p.is_file() and not p.is_symlink()}==updated,
          'reconstructed sources')
    meta=json.loads((PORT/'build.json').read_bytes())
    check(meta['toolchain'].startswith('Lean (version 4.36.0,') and meta['project_cache_at_start']==0 and
          meta['frozen_source']==ORIGINAL and meta['port']==MIGRATED and meta['project_objects']==931,
          'compiler and inputs')
    log=(PORT/'build.log').read_text(encoding='utf-8')
    check(sha(PORT/'build.log')==meta['build_log'] and
          log.rstrip().endswith('Build completed successfully (6648 jobs).') and
          "'Verify26.confirm' depends on axioms:" in log and not re.search(r'^(?:error|warning):',log,re.M),
          'Lean 4.36 build transcript')
    check(sha(PORT/'objects.sha256')==meta['object_inventory'] and set(inventory(PORT/'objects.sha256'))==
          {Path(name).stem+'.olean' for name in updated if name.endswith('.lean')},'4.36 project objects')
    print('PASS reconstructed every Lean 4.36 input and verified the 931-module build record.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prepare',type=Path,help='keep the 4.36 tree at this new path, which must not exist')
    a=p.parse_args()
    source_check()
    exported()
    if a.prepare:
        port(a.prepare.resolve())
        print('Prepared',a.prepare.resolve()/'lean')
    else:
        with TemporaryDirectory() as td:
            port(Path(td)/'build')
    print('Evidence and source checks only. No Lean compilation or kernel replay was run by this command.')
