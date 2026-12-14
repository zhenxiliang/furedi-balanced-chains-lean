"""Check exact source hashes and local import graph of Furedi.lean. No build is invoked."""
from inventories import base
from hashlib import sha256
from pathlib import Path
import re
assert __debug__
def audit():
 manifest=(base/'CODE.sha256').read_text().splitlines()
 names=set()
 for entry in manifest:
  exp,path=entry.split()
  assert path not in names and (base/path).is_file(),path
  assert sha256((base/path).read_bytes()).hexdigest()==exp,path
  names.add(path)
 assert {p.relative_to(base).as_posix() for p in (base/'lean').glob('*') if p.is_file()}==names
 print('Manifest',len(names),sha256((base/'CODE.sha256').read_bytes()).hexdigest())
 active=set();external=set()
 def read(module):
  if module in active:return
  path=base/'lean'/(module+'.lean')
  if not path.exists():external.add(module);return
  active.add(module)
  for name in re.findall(r'^import ([\w.]+)',path.read_text(),re.M):read(name)
 read('Furedi')
 print('Local modules reachable',len(active),'of',sum(f.endswith('.lean') for f in names))
 print('Not imported locally',sorted(p.stem for p in (base/'lean').glob('*.lean') if p.stem not in active))
 print('External module count',len(external))
 core=['FullStrips','FullAssemble','MIAll','FTComplete','PBlocks','DWHigh','EXShadowBound','GFiniteAll','NCLayers','INCentral','XSTop']
 assert all(n in active for n in core)
 for path in [base/'paper/chains.tex',base/'paper/chains.pdf',base/'reviews/source/Statement26.lean']:
  print(path.relative_to(base).as_posix(),sha256(path.read_bytes()).hexdigest())
if __name__=='__main__':audit()
