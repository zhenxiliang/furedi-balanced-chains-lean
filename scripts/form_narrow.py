"""Turn untrusted boxes into closed, independently checkable Lean declarations."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import csv,sys
work=Path(__file__).resolve().parent
out=work.parent/"lean"
seq=defaultdict(list)
source=work/'_rw_narrow_hints.csv'
assert sha256(source.read_bytes()).hexdigest()=='5c85a329a1caacf602526c2fd894586c8313926b68acbfe090d004092d670ae3'
for row in csv.DictReader(source.open()):
 h,mode,L,U,n=map(int,[row[k]for k in ('h','long','L','U','method')])
 seq[(h,mode)].append((L,U,n,row['low'],row['high'],row['caps']))
def tree(names):
 if len(names)==1:return names[0]
 j=len(names)//2
 return "(Certified.link "+tree(names[:j])+" "+tree(names[j:])+")"
def emit(h,write=True):
 lines=['import MIRange','','/-! Exact integer intervals for height '+str(h)+'. The search and all','auxiliary chart proposals are outside the trusted computation. -/','namespace Furedi.Outer.Design.Middle','set_option Elab.async false','set_option maxHeartbeats 100000000','set_option maxRecDepth 160000','set_option exponentiation.threshold 200000','']
 groups=[]
 for mode in (0,1):
  sign='true' if mode else 'false'
  m=max(2102,h*h*10**10//7853981634);names=[]
  for i,(l,u,n,x,y,z)in enumerate(seq[(h,mode)]):
   assert l==m and l<=u,(l,m)
   m=u+1
   token=f'v{h}_{mode}_{i}'
   arg=f'{h} {sign} {l} {u}'
   if n==0:
    lines.append(f'private theorem {token} : Certified {arg} := Certified.vacant {l} {u} (by decide +kernel)')
   else:
    hint=f'{n} {x} {y} {z}'
    lines.extend([f'private theorem {token}_a : admissible {arg} := by decide +kernel',
      f'private theorem {token}_b : precise {arg} {hint} := by decide +kernel',
      f'private theorem {token} : Certified {arg} := Certified.active {l} {u} {hint} {token}_a {token}_b'])
   names.append(token)
  assert m==(h+1)**2*10**10//7853981633+1
  groups.append(tree(names))
 lines.extend(['',f'theorem height{h} : Confirm {h} :=','  duplex '+groups[0], '    '+groups[1], '', 'end Furedi.Outer.Design.Middle',''])
 s='\n'.join(lines)
 f=out/f'MIPart{h}.lean'
 if write:f.write_text(s)
 else:assert f.read_text()==s
if __name__=='__main__':
 for i in range(int(sys.argv[1]),int(sys.argv[2])+1):emit(i)

