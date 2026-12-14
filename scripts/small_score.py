"""Exact integer checks checked directly in Lean for dimensions 53 to 119."""
from math import comb
from pathlib import Path
out=Path(__file__).resolve().parents[1]/'lean'
def emit(start,end):
 s="import XAMetric\nnamespace Furedi.Outer\nset_option maxRecDepth 100000\nset_option maxHeartbeats 60000000\nset_option Elab.async false\n"
 for n in range(start,end+1,2):
  m=n//2;q=m-(1<<(n-1))//comb(n,m)
  s+=f"\ntheorem bound{n} : CardTest {n} {m} {q} := by decide +kernel\n"
 s+="\nend Furedi.Outer"
 return s
for i in range(53,120,8):
 f=out/f'XAScore{i}.lean'
 a=emit(i,min(119,i+6))
 if f.exists():assert f.read_text().strip()==a
 else:f.write_text(a+'\n')

