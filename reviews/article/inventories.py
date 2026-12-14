"""Read literal and packed Lean stocks as integers, no imported project code."""
import re,json,gzip,ast,os,sys
from math import comb
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
def basedir():
 return Path(os.environ.get('BASE',str(Path(__file__).resolve().parents[4]/'furedi26-formal')))
base=basedir()
stats=Counter()
extreme={}
def hi(key,xx):
 if key not in extreme or xx>extreme[key]:extreme[key]=xx
def stock(raw):
 out=[]
 for x in re.findall(r'\((\d+),⟨([^⟩]+)⟩\)',raw):
  pieces=[tuple(map(int,r.split())) for r in re.findall(r'\.(?:one|swap) ([0-9 ]+)',x[1])]
  assert len(pieces)==x[1].count('.') and pieces
  out.append((int(x[0]),pieces))
 assert len(out)==raw.count('⟨')>0
 return out
def rows_in_lean():
 files=[base/'lean/XSData.lean',*(base/'lean').glob('FTLocal*.lean'),*(base/'lean').glob('FTMove[0-9]*.lean')]
 for path in sorted(files):
  for part in re.split(r'(?=private def (?:xs|data|table)\d+ :)',path.read_text())[1:]:
   n=int(re.match(r'private def (?:xs|data|table)(\d+)',part)[1])
   decl,proof=part.split('\n\ntheorem ',1)
   sa=proof.split(':=')[1].strip().split('(by decide')[0].split()
   short=n<=277
   assert sa[0] in ('Short.checked','checked','run','run_transfer')
   assert int(sa[1])==n
   m,q,h,K,detail=map(int,sa[2:7])
   c=int(sa[7]=='true')
   style=int(sa[8]=='true')
   assert sa[7] in ['true','false'] and (sa[8] in ['true','false'] or sa[0]=='run_transfer')
   if 'MoveData' in decl:
    decl,moves=decl.split('\n\nprivate def ')
    transfers=ast.literal_eval(moves.split(':=')[1].strip())
   else:transfers=[]
   assert bool(transfers)==(sa[0]=='run_transfer')
   dat=decl.split(':=')[1]
   yield n,(m,q,h,K,c,style,detail,stock(dat) if short else ast.literal_eval(dat.strip()),transfers)
def tiny(n,m,q,hh):
 S=10**6
 def root(d):
  y=n*S*S//(2*d)
  x=1000000 if y>=10**10 else 10000 if y>=10**6 else 100 if y>=100 else 10
  for _ in range(8):x=(x+y//x)//2+1
  if y==0:x=1
  if x*x<=y:x+=y+1
  assert x*x*2*d>n*S*S
  return x
 for u in range(q,m):
  N=comb(n,u); v=n-u-1; B=[comb(v,i) for i in range(u+1)]
  U=[sum(comb(u+1,s) for s in range(a))*2**v for a in range(u+1)]
  Reg=Top=0
  for r in range(1,u+1):
   for i in range(r):
    common=comb(u,u+1-r+i)
    term=min(comb(n,r),U[r-i])*(root(common*B[i])+root(common*B[i+1]))
    if r<u:Reg+=term
    if r==u and i>0:Top+=term
  assert 2*Reg<=S*N
  stats['(6.1)']+=1
  hi('max(6.1)',(Q(2*Reg,S*N),n,u))
  if u==q:
   p=Q(comb(n,q+1)-N,N)
   assert p>=Q('.09') and q*v*(p-Q('.09'))**2>=2*n*p and 100*Top<=9*S*N
   stats['(6.2)']+=1
   hi('max special sum',(Q(Top,S*N),n,u))
   hi('max reciprocal tail margin',(2*n*p/(q*v*(p-Q('.09'))**2),n,u))
def check(n,record,original):
 m,q,h,K,c,style,detail,raw,shifts=record
 # Derive ranks from bottom to top, retain each original length separately.
 N=[1]
 for j in range(1,m+1):N.append(N[-1]*(n+1-j)//j)
 W=N[m]
 assert W==comb(n,m) and sum(N)==2**(n-1)
 X=2**(n-1)-h*W
 assert n==2*m+1 and q==m-h and 0<=X<W and c==int(X*2>W) and style<=c
 assert 3<=h and h+6<=K<=q-2
 if n>119:assert 100*q>=43*n and 100*h*h<=49*n
 else:tiny(n,m,q,h)
 on,ostyle,beta,cut,moves=original
 assert (n,style,K)==(on,ostyle,cut)
 if n>=279:assert beta==detail
 assert len(moves)==len(shifts)
 stats['n']+=1;stats['style='+str(style)]+=1;stats['transfer_dims']+=bool(shifts)
 H=q-K
 used=[0]*(K+1);capacity=[0]*(K+1)
 hits=[0]*h
 targets=[N[q+1]]+[N[q+t+1]-N[q+t] for t in range(1,h)]
 count=0
 for birth in range(q+1):
  nr=N[birth]-(N[birth-1] if birth else 0)
  i=q+1-birth
  keep=min(i,K)-(c==1 and i==K+1)
  assert 1<=keep<=K
  leftover=i-keep
  assert not(c and leftover==1)
  capacity[keep]+=nr
  if c:
   hits[2]+=nr*(leftover%2)
   hits[1]+=nr*((leftover-3*(leftover%2))//2)
  else:hits[1]+=nr*leftover
  count+=nr*leftover
 stats['birth_classes']+=q+1
 assert count==sum(N[:H+1])+c*(N[H]-N[H-1])
 assert hits[2]==c*comb(n-1,H-2)
 assert hits[1]*(1+c)+hits[2]*3==count
 assert sum(capacity)==N[q]
 busy=pairs=0
 def extent(ts):return sum(sum(z)+(1 if len(z)==2 else c) for z in ts)
 def unpack(word):
  a=[]
  while word:
   word,t=divmod(word,(h+1)**2)
   r,l=divmod(t,h+1)
   assert 0<l<=h and 0<=r<=h
   a.append((l-1,r-1) if r else (l-1,))
  assert 1<=len(a)<=K+2
  return a
 def add(times,ts,dk=0,ds=0):
  nonlocal count,busy,pairs
  assert times>=0
  size=extent(ts)
  k=size+dk-ds
  assert 1<=size<=K and 1<=k<=K
  assert ts[0][0]==0 and (style==0 or ts[0].count(0)==1)
  if not style:assert all(0 not in z for z in ts[1:])
  assert all(sum(z)+(1 if len(z)==2 else c)>0 for z in ts[1:])
  assert all(len(z) in [1,2] and all(0<=u<h for u in z) for z in ts)
  for z in ts:
   for u in z:hits[u]+=times
   if len(z)==2:pairs+=times
  busy+=times*(ts[0]==(0,0))
  used[k]+=times
  count+=times*size
  stats['templates/test']+=1
 for (weight,d,key),(j,u,s,t,v,w) in zip(shifts,moves):
  donor=unpack(key)
  assert (j,u,s,t,v,w)==(extent(donor)+d,1,d,d,1,weight)
  assert style==0 and n>=279 and 1<=d<min(h,j) and j+2<=K
  B=(weight*W)//2**54
  assert B*n*n>=64*W
  r=q-j+d; a=(r+q-1)//2; b=n-1-a
  assert r<=a-4 and q>=a+5 and min(a,b)>=124 and 100*min(a,b)>=44*n
  for r0,u0,v0 in [(r,a,b),(n-q,b,a)]:
   assert 20<=r0<=u0-4 and abs(r0-v0)>=20
  add(B,donor,dk=d); add(B,[(0,d)],ds=d)
  stats['movements']+=1
  hi('max inverse size slack',(Q(64*W,B*n*n),n,d))
  hi('negative min rank gap',(r-q,n,d))
  if n==279:print('n=279 table',m,q,h,K,'j,d',j,d,'r q a',r,q,a)
 if n<=277:
  for times,ts in raw:add(times,ts)
  dummy=detail
 else:
  assert len(raw)==K
  R=W//(2**beta)
  for k,(main,exceptions) in enumerate(raw,1):
   total=capacity[k]-used[k]-(2*R*(h-1+c) if k==h+6 else 0)
   assert total>0
   surplus=total
   for ratio,word in exceptions:
    a=total*ratio//2**64
    surplus-=a
    ts=unpack(word);assert extent(ts)==k
    add(a,ts)
   ts=unpack(main);assert extent(ts)==k
   add(surplus,ts)
  def fill(length):
   assert length>=0 and (not c or length!=1)
   if not c:return [(1,)]*length
   return [(1,)]*((length-3*(length%2))//2)+[(2,)]*(length%2)
  def pad(*ts):
   return list(ts)+fill(h+6-extent(ts))
  def alt(t):
   if not c:
    if t==1:return pad((0,1),(1,),(1,),(1,)),pad((0,1),(1,1))
    return pad((0,1),(t,)),pad((0,1),*fill(t))
   if t==0:
    if style:return pad((0,),(0,0)),pad((0,),(0,))
    return pad((0,0)),pad((0,))
   if t==1:return pad((0,),(1,1)),pad((0,),(2,))
   if t==2:return pad((0,),(1,2)),pad((0,),(1,),(1,))
   return pad((0,),(t,)),pad((0,),*fill(t+1))
  # Preload the negative member of every pair, solve by sparse elimination.
  A={u:alt(u) for u in range(1-c,h)}
  deficit=targets.copy()
  for u in range(h):deficit[u]-=hits[u]
  vectors={}
  for u,(up,down) in A.items():
   minus=Counter(t for z in down for t in z);plus=Counter(t for z in up for t in z)
   for t,x in minus.items():deficit[t]-=2*R*x
   vectors[u]={t:plus[t]-minus[t] for t in set(plus)|set(minus) if plus[t]!=minus[t]}
  changes={}
  for u in reversed(range(2+c,h)):
   value=deficit[u]
   assert vectors[u][u]==1
   for t,v in vectors[u].items():deficit[t]-=value*v
   changes[u]=value
  if not c:changes[1]=deficit[1]
  else:
   changes[0]=deficit[0]
   a,b=vectors[1][1],vectors[2][1]
   g,k=vectors[1][2],vectors[2][2]
   det=a*k-b*g
   assert abs(det)==1
   changes[1]=(k*deficit[1]-b*deficit[2])//det
   changes[2]=(a*deficit[2]-g*deficit[1])//det
  for u,(a,b) in A.items():
   add(changes[u],a)
   add(2*R-changes[u],b)
  dummy=targets[0]-hits[0]
 assert hits[0]+dummy==targets[0]
 assert dummy>=0 and (dummy==0 or (not c and not style))
 hits[0]+=dummy
 assert used==capacity and hits==targets
 assert count==sum(N[:q+1])
 assert pairs==min(X,W-X)
 if n<=119:
  assert N[q+1]<=2*N[q] and dummy<=N[q]-busy
 else:assert dummy<=N[q-5]
 if not style:assert busy+dummy==N[q+1]-N[q]
 else:assert busy==dummy==0
if __name__=='__main__':
 assert __debug__
 x=[]
 for f in [open(base/'proof/small.jsonl'),gzip.open(base/'proof/compact-121-4201.jsonl.gz','rt')]:
  for raw in f:
   r=json.loads(raw)
   if r[0]>=53:x.append(r[:5])
 rows=sorted(rows_in_lean())
 assert [n for n,_ in rows]==list(range(53,4202,2)) and len(x)==len(rows)
 for (n,rec),ori in zip(rows,x):
  if n%500==1:print(n,'OK',flush=True)
  check(n,rec,ori)
 print(stats)
 for k,(v,n,j) in sorted(extreme.items()):print(k,float(v),n,j)
