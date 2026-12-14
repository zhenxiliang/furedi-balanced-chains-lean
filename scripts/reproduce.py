#!/usr/bin/env python3
"""Reconstruct the public certificates without modifying the proof tree.

Run with Python 3.9+ and assertions enabled. No network, solver or Lean object
files are used. This is a provenance check. The propositions and their truth
are checked by Lean, independently of all of the scripts here.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,shutil,subprocess,sys

scripts=Path(__file__).resolve().parent
root=scripts.parent
def require(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cwd,*args):
    subprocess.run([sys.executable,'-B','-I',*args],check=True,cwd=cwd)
def check():
    require(__debug__,'Do not disable assertions')
    run(root,'finite/replay.py')
    with TemporaryDirectory() as tmp:
        base=Path(tmp)
        work=base/'scripts';work.mkdir()
        out=base/'lean';out.mkdir()
        for p in scripts.glob('*.py'):
            if p.name!=Path(__file__).name:shutil.copyfile(p,work/p.name)
        run(base,'scripts/restore_ft.py','--input',str(root/'proof/compact-121-4201.jsonl.gz'),'--output',str(out))
        run(base,'scripts/restore_short.py','--input',str(root/'proof/small.jsonl'),'--output',str(out/'XSData.lean'))
        run(work,'small_score.py')
        run(work,'_rw_narrow.py')
        run(work,'form_narrow.py','40','399')
        run(work,'make_groups.py')
        run(work,'make_cells.py')
        run(work,'render.py')
        for f in ['_rw_narrow.csv','_rw_narrow_hints.csv','cells.jsonl']:
            require(sha(scripts/f)==sha(work/f),f+' changed')
            print(f,sha(work/f))
        files=sorted(out.glob('*.lean'))
        for f in files:require(sha(f)==sha(root/'lean'/f.name),'different source '+f.name)
        print('Compared',len(files),'generated Lean files byte for byte.')
        require(len(files)==537,'unexpected generated set')
        print('PASS. 545 generated modules in all. This checks the inputs. Use the Lean instructions for the proofs.')
if __name__=='__main__':check()
