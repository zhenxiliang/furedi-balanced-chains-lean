"""Sampled, exact-integer physical cut reconstruction for the paper §7, using actual coefficients and no interval bounds."""
from middle import scan,up
from collections import Counter,defaultdict
from math import comb,gcd
from itertools import groupby
assert __debug__
leaves=defaultdict(list)
for h,c,l,u,N,_,_,caps in scan():
 if N:leaves[h,c].append((l,u,caps))
stats=Counter()
examples={}
def seen(key,n):
 if key not in examples:examples[key]=n
def reconstruct(n,reverse):
 m=n//2;M=m+1;W=comb(n,m);h,X=divmod(2**(n-1),W)
 q=m-h;c=int(2*X>W); E=min(X,W-X)
 assert 40<=h<400
 caps,=[z for l,u,z in leaves[h,c] if l<=M<=u]
 caps=[0]+[(caps>>(9*(d-1)))&511 for d in range(1,1+46*h//100)]
 assert n==2*M-1 and 100*(m-3*h-8)>=44*n and 43*n<=100*q
 # Actual rank widths, no approximations.
 R=[W]
 for i in range(1,M+1):R.append(R[-1]*(M-i)//(M+i))
 assert R[-1]==0 and R[-2]==1 and sum(R)==2**(n-1)
 P=R[h];pool=R[h+1];e=R[h-1]-P
 s=Counter({i:R[h+i-1]-R[h+i] for i in range(1,q+2)})
 v=[R[h-1]]+[R[h-t-1]-R[h-t] for t in range(1,h)]
 assert sum(s.values())==P and sum(v)==W
 assert sum(i*x for i,x in s.items())+sum((h-t)*x for t,x in enumerate(v))==W*h+X
 U=min(E,s[1]); Z=min(E-U,pool); lost=E-U-Z
 v[0]-=P+U
 if not c:v[1]-=s[1]-U
 selected=[0]*h;rem=pool
 for j in range(h-1,0,-1):
  x=min(v[j],rem);v[j]-=x;selected[j]=x;rem-=x
 assert not rem and selected[1]==0
 T=Counter({1:s[1]});cum=0;paid=0
 for t in range(1,h):
  cum+=selected[t]
  chosen=cum*Z//pool-paid;paid+=chosen
  T[t+1]+=chosen;T[t+2*c]+=selected[t]-chosen
 assert paid==Z and sum(T.values())==P and all(x>=0 for x in v)
 A=Counter();wanted=2*lost;odd=[]
 for t,x in enumerate(v):
  use=min(x,wanted);wanted-=use
  A[t+c]+=x-use;A[2*t+1]+=use//2
  if use%2:odd.append(t)
 assert not wanted and len(odd)%2==0
 if odd:seen('odd mix',n)
 while odd:
  t=odd.pop();u=odd.pop(0 if reverse else -1);A[t+u+1]+=1
 assert A[0]<=R[h+5]
 if A[0]:seen('virtual requests',n)
 if U<E and Z<pool:seen('partial Z',n)
 if lost:seen('auxiliary pairs',n)
 if E<=s[1]:seen('limited E',n)
 if c and s[1]>U:seen('single long zero at main',n)
 if not c and s[1]>U:seen('fixed short 0,1 at main',n)
 jobs=sum(d*x for d,x in A.items());total=sum(i*x for i,x in s.items())
 assert jobs+sum(i*x for i,x in T.items())==total
 r=s-T;g=T-s
 assert min(g)<=h//2<=max(g) and sorted(g)==list(range(min(g),max(g)+1))
 a=min(g)-1;b=max(g);assert all(i<=a or i>b for i in r)
 I=h//10;J=2*h//5;K=19*h//10;d0=up(9*h,100);d1=46*h//100
 B=up(2*W,n*n)
 assert all(t<=d1 for t,x in A.items() if x)
 supply=Counter();need=Counter();phase=set()
 maxUpper=defaultdict(lambda:-1);minLower=defaultdict(lambda:10**6);has_primary=Counter()
 def seam(d,p,il,jl,ir,jr):
  if not p:return
  assert 1<=p<d and min(il,ir)>=caps[d]+d+8 and max(jl,jr)<=caps[d]
  # Paper as supplied and Lean RWSweep.slice, respectively.
  for version,i,j,t in [(0,il,jr,d-p),(1,ir,jl,p)]:
   key=(d,p,version)
   maxUpper[key]=max(maxUpper[key],j+t-1)
   minLower[key]=min(minLower[key],i-(d-t))
  stats['seam witnesses']+=1
 def reserve(i,j,x):
  r[i]-=x;g[j]-=x
  assert r[i]>=0 and g[j]>=0
 for d in range(1,d1+1):
  C=1+d*up(up(6*h,5)-1,d);k=caps[d]
  assert J+d0-1<=k<=h+1 and k+d+8<=min(K,J+C)
  if d>=d0:
   reserve(I,I+d,C*B)
   assert I+8<=J;has_primary[d]+=C*B
  elif A[d]>=C*B:
   A[d]-=C*B
  else:
   if A[d]:
    seen('rare short',n);print('rare',n,'long',c,'reverse',reverse,'size',d,'count',A[d] if A[d]<100 else 'large','J,K',J,K,flush=True)
    reserve(K,J,A[d]);supply[K,J+d]+=A[d]
    assert J+d<=k and K>=k+d+8
    A[d]=0
   continue
  phase.add(d);reserve(J+C,J,d*B)
  assert C*d==d*C and C>=d
  for t in range(1,d):
   p=t*C%d;assert p==t
   seam(d,p,J+C,J,J+C,J)
   stats['threshold groups']+=1
 for t,x in A.items():
  if t>0 and x:need[t]+=x
 assert sum(r.values())==sum(g.values())
 # Couple the residual intervals using a greedy stream, which is equivalent to overlap of half-open intervals.
 nextgoal=iter(sorted(g))
 j=next(nextgoal)
 for i in sorted(r):
  while r[i]:
   while not g[j]:j=next(nextgoal)
   count=min(r[i],g[j]);r[i]-=count;g[j]-=count
   if i<=a:
    d=j-i
    assert d0<=d<=d1 and i+8<=J and d in phase
    need[d]+=count;has_primary[d]+=count
   else:
    assert i>b and i>j>=J
    supply[i,j]+=count
 assert not any(g.values())
 assert all(count>=B for count in has_primary.values())
 assert sum((i-j)*x for (i,j),x in supply.items())==sum(d*x for d,x in need.items())
 assert all(d in phase for d,x in need.items() if x)
 # Test all actual ordinary intersections, all possible seam residues and the global
 # gap after arbitrary regrouping by (length, deep-part length).
 orders=iter(sorted(need));d=next(orders)
 off=0;left=d*need[d];p_prev=0;old_i=0
 for (i,j),count in sorted(supply.items()):
  row=(i-j)*count;length=i-j
  if p_prev:seam(d,p_prev,old_i,old_j,i,j)
  used=0
  while row:
   if not left:
    d=next(orders);left=d*need[d];off=0
   amount=min(row,left)
   assert amount>0 and J<=j<=caps[d] and i>=caps[d]+d+8
   assert q-(j+d-1)>=m-3*h-3 and length>=d+8
   stats['actual ordinary overlaps']+=1
   # Internal seams in this overlap occur at multiples of length. Residues
   # of the consumed job length repeat after d/gcd(length,d) steps.
   t=used//length+1
   for rep in range(min(d//gcd(length,d),max(0,(used+amount-1)//length-t+1))):
    p=(off+(t+rep)*length-used)%d
    if p:seam(d,p,i,j,i,j)
   used+=amount;off+=amount;left-=amount;row-=amount
  p_prev=off%d;old_i=i;old_j=j
 assert not p_prev and not left and next(orders,None)==None
 for (d,p,vrs),x in maxUpper.items():
  assert d in phase and 1<=p<d
  assert minLower[d,p,vrs]>=x+9
  assert q-x>=m-3*h-3
  if minLower[d,p,vrs]==x+9:seen('tight rank gap',n)
 stats['dimensions x pairing orders']+=1
 stats['original length classes']+=len(s)
if __name__=='__main__':
 for n in list(range(4203,4504,2))+[4643,5001,5679,6189,7001,8001,8117,8121,8123,8125,9937,10001,10401,11115,11997,12901,13501,18711,20003,23451]:
  for rev in range(2):reconstruct(n,rev)
 print(stats);print(examples)
