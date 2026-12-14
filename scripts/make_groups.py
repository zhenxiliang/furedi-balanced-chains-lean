from pathlib import Path
def group(a,b):
 r=[f'import MIPart{j}'for j in range(a,b+1)]
 r.extend(['','namespace Furedi.Outer.Design.Middle','set_option maxHeartbeats 2000000',
    f'theorem cover{a} (h : ℕ) (lo : {a}≤h) (hi : h≤{b}) : Confirm h := by','  interval_cases h']+
    [f'  · exact height{j}'for j in range(a,b+1)]+['','end Furedi.Outer.Design.Middle',''])
 return '\n'.join(r)
def all_heights():
 r=[f'import MIGroup{a}'for a in range(40,400,20)]
 r+=['','namespace Furedi.Outer.Design.Middle','set_option maxHeartbeats 3000000',
    'theorem complete (h : ℕ) (lo : 40≤h) (hi : h<400) : Confirm h := by']
 for a in range(40,380,20):
  r+=[f'  by_cases k{a} : h≤{a+19}',f'  · exact cover{a} h (by omega) k{a}']
 r.extend(['  exact cover380 h (by omega) (by omega)','','end Furedi.Outer.Design.Middle',''])
 return '\n'.join(r)
def groups(p,check=False):
 def put(x,s):
  if check:assert x.read_text()==s
  else:x.write_text(s)
 for a in range(40,400,20):put(p/f'MIGroup{a}.lean',group(a,a+19))
 put(p/'MIAll.lean',all_heights())
if __name__=="__main__":groups(Path(__file__).resolve().parents[1]/'lean')

