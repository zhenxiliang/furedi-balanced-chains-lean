"""Small-instance exhaustive audits of the unbounded arguments §§2,3,4."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import comb
assert __debug__
stats=Counter()
def size(x):return bin(x).count('1')
def levels(n):
 return [[x for x in range(2**n) if size(x)==r] for r in range(n+1)]
def transport(n):
 # Use one unit at a time; this spans all multiplicity arrays by linearity.
 L=levels(n)
 for u in range(n):
  v=n-u-1;J=u+1
  for r in range(u+1):
   nr=len(L[r])
   degX=comb(u,r)
   def delta(z,x):return F(nr*(x&z==x),degX)-1
   rows=Counter();cols=Counter()
   edges=[(z,y,y^z) for z in L[u] for y in L[J] if z&y==z]
   for z,y,a in edges:
    for i in range(min(r,v)):
     A=[x for x in L[r] if x&a and size(x&~y)==i]
     B=[x for x in L[r] if not x&a and size(x&~y)==i+1]
     tail=sum(size(x&~y)>i for x in L[r])
     assert len(A)==comb(u,J-r+i)*comb(v,i)>0
     assert len(B)==comb(u,J-r+i)*comb(v,i+1)>0
     for x in A+B:
      part=F(tail,len(A)) if x in A else -F(tail,len(B))
      rows[x,z]+=part;cols[x,y]+=part
     stats['terms']+=1
    stats['edge ranks']+=1
   assert all(not a for a in rows.values())
   for x,y in product(L[r],L[J]):
    expected=F(nr*(x&y==x),comb(J,r))-1
    assert cols[x,y]==J*expected
    assert sum(delta(z,x) for z in L[u] if z&y==z)==J*expected
    stats['basis cols']+=1
def injections(A,B):
 for images in product(*[[j for j,y in enumerate(B) if x&y==x] for x in A]):
  if len(set(images))==len(A):yield images
def all_marked(distr,k):
 # x indexes a mask of selected points in a k-point rank
 s=sum(distr.values())
 for b in [0,1]:
  count=[0]*(1<<k)
  for x,v in distr.items():count[x if b else (1<<k)-1-x]+=v
  for a in range(k):
   for j in range(1<<k):
    if not(j>>a)&1:count[j]+=count[j+(1<<a)]
  assert count[0]==s and all(count[1<<j]==count[1] for j in range(k))
  for mask in range(1,1<<k):
   d=size(mask)
   assert count[mask]*s**(d-1)<=count[1]**d
   stats['negative-correlation subsets']+=1
for n in range(1,8):transport(n)
for n in range(2,6):
 L=levels(n)
 for u in range(n//2):
  dist=Counter(sum(1<<v for v in img) for img in injections(L[u],L[u+1]))
  all_marked(dist,len(L[u+1]))
# Enumerate all chain configurations and no-replacement assignments at n=4.
L=levels(4)
for r in range(3):
 partitions=Counter()
 for first,second in product(injections(L[0],L[1]),injections(L[1],L[2])):
  # For each of the three possible chain lengths, record the rank-r live indices.
  starts=[(),(),()]
  if r==0:starts=[(),(),(0,)]
  elif r==1:starts=[(),tuple(i for i in range(4) if i!=first[0]),first]
  else:starts=[tuple(i for i in range(6) if i not in second),tuple(j for i,j in enumerate(second) if i!=first[0]),(second[first[0]],)]
  partitions[tuple(tuple(sorted(a)) for a in starts)]+=1
 ranges=[range(len(t)+1) for t in next(iter(partitions))]
 for marked in product(*ranges):
  dist=Counter()
  for bands,m in partitions.items():
   for assignments in product(*(combinations(places,z) for places,z in zip(bands,marked))):
    dist[sum(1<<j for selections in assignments for j in selections)]+=m
  all_marked(dist,len(L[r]))
  stats['marked configurations']+=1
def matchings(nodes):
 if not nodes:yield ();return
 start=nodes[0]
 yield from matchings(nodes[1:])
 for i,v in enumerate(nodes[1:],1):
  for rest in matchings(nodes[1:i]+nodes[i+1:]):
   yield ((start,v),)+rest
for W in range(1,8):
 groups=[[] for _ in range(W//2+1)]
 for edges in matchings(tuple(range(W))):
  candidates={sum(1<<v for v in end) for end in product(*edges)}
  groups[len(edges)].append(candidates)
 for g in groups:
  for left,right in product(g,g):
   assert any(a&b==0 for a,b in product(left,right))
   stats['central matched pairs']+=1
print(stats)
