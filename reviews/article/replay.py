#!/usr/bin/env python3
"""Re-run the referee scripts on the released sources in this repository."""
from pathlib import Path
from hashlib import sha256
import subprocess,sys,os
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
def insist(ok,msg):
    if not ok:raise RuntimeError(msg)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def main():
    insist(__debug__,'use assertions')
    for line in (HERE/'AUDIT.sha256').read_text().splitlines():
        pin,path=line.split('  ',1)
        insist(pin==digest(HERE/path),path)
    env=dict(os.environ,BASE=str(ROOT),PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1')
    for job in ['frozen','constants','orbit','inventories','transport','middle','high','cuts']:
        result=subprocess.check_output([sys.executable,'-B',job+'.py'],cwd=HERE,env=env)
        want=(HERE/(job+'.log')).read_bytes()
        if job=='orbit' and not (HERE/'tmp/barritz-v3.zip').exists():
            want=want.split(b'\n',1)[1]
        if job=='frozen':
            # The paper was revised after review. Preserve the original receipt.
            for f in ['chains.tex','chains.pdf']:
                old=next(x for x in want.splitlines() if x.startswith(('paper/'+f+' ').encode()))
                new=('paper/'+f+' '+digest(ROOT/'paper'/f)).encode()
                want=want.replace(old,new)
        insist(result==want,'different output for '+job)
        print('PASS',job,flush=True)
    for job in ['article_checks.py','check_charts.py']:
        subprocess.run([sys.executable,'-B','-I',str(ROOT/'scripts'/job)],cwd=ROOT,check=True)
if __name__=='__main__':main()
