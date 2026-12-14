"""Render explicit finite charts. Each Lean file independently checks its data."""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parents[1]/'lean'
home=Path(__file__).resolve().parent
def row(v):return '⟨'+','.join(map(str,v))+'⟩'
def name(k):return 'PCase'+str(k).zfill(3)
def goal(r):
 l,h,a,b=r['key']
 return 'Proves '+str(a>=500000).lower()+' '+' '.join(map(str,[l,h,a,b]))
def showAtlas(p,full,t):
 return '⟨'+str(p)+','+str(full)+',[\n'+',\n'.join('    '+row(v)for v in t)+']⟩'
def showcheck(i,d):
 l,h,a,b=d["key"]
 base=name(i)
 the=f'{base}_pass'
 tgt=goal(d)
 p=str(d['p'])
 rect=row([l,h,a,b,str(a>=500000).lower()])
 return f'''import PTest

/-! A finite collection of rank and demand intervals. All comparisons
are recomputed within the Lean kernel by the last three checks below. -/
namespace Furedi.Outer.Design.Panels.Map
set_option maxRecDepth 140000
set_option maxHeartbeats 200000000
set_option Elab.async false

private def panelData : Panels.Map where
  panel := {rect}
  pieces := {d["part"]}
  x := {d["x"]}
  y := {d["y"]}
  low := {showAtlas(p,*d["low"])}
  high := {showAtlas(p,*d["high"])}
  bins := [
{',NEWLINE'.join('    '+row(r)for r in d["bins"])}]

private theorem low_verified : panelData.low.admitted panelData.model.rawL panelData.model.goalL
    (-panelData.model.au-Chart.unitError) (-panelData.model.al) := by decide +kernel

private theorem high_verified : panelData.high.admitted panelData.model.rawH panelData.model.goalH
    (panelData.model.bl-Chart.unitError) panelData.model.bu := by decide +kernel

private theorem volumes_verified : panelData.table.general := by decide +kernel

theorem {the} : {tgt} := by
  refine panelData.proves (by decide) (by decide) ?_
  rw [passes,Chart.Case.covers,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨by decide,⟨low_verified,high_verified⟩,volumes_verified⟩

end Furedi.Outer.Design.Panels.Map
'''.replace('NEWLINE','\n')
def term(op,arr):
 if len(arr)==1:return arr[0]
 k=len(arr)//2
 return '('+op+' '+term(op,arr[:k])+' '+term(op,arr[k:])+')'
def main(data):
 imports=['import '+name(k)for k in range(len(data))]
 heights=[]
 prev=399
 for lo,hi in sorted(set(tuple(d['key'][:2])for d in data)):
  assert lo==prev+1
  prev=hi;letters=[]
  for sign in [0,500000]:
   m=sign;group=[]
   for k,d in enumerate(data):
    l,h,a,b=d['key']
    if (l,h)!=(lo,hi) or (a//500000)*500000!=sign:continue
    assert m==a and m<b
    group.append(name(k)+'_pass')
    m=b
   assert m==sign+500000
   letters.append(term('link',group))
  heights.append(term('cover',letters))
 assert prev==9999
 return '\n'.join(imports)+'''

namespace Furedi.Outer.Design.Panels.Map

theorem all_panels : Bridge 400 9999 :=
  '''+term('chain',heights)+'''

end Furedi.Outer.Design.Panels.Map
'''
def emit(check=False,one=False):
 def put(n,s):
  p=root/(n+'.lean')
  if check:assert p.read_text()==s
  else:p.write_text(s)
 rows=list(map(json.loads,(home/'cells.jsonl').read_text().splitlines()))
 for i,d in enumerate(rows):
  put(name(i),showcheck(i,d))
  if one:return
 put('PBlocks',main(rows))
 print(len(rows),'verified input sections')
if __name__=='__main__':emit('--check'in sys.argv,'--one'in sys.argv)

