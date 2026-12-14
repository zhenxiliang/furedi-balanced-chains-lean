"""Integer search for reusable quantile certificates at 400 <= h < 10000.
The output is a hint. Every entry, including the choice of constants bounding
the two turning points, is re-evaluated by Lean.
"""
from math import ceil
from functools import lru_cache
from bisect import bisect_left, bisect_right
from pathlib import Path
import time,sys,json,hashlib
V=10**6
S=10**18
M=10000
eps=10**13
INF=10**50
def ceildiv(a,b):return (a+b-1)//b
@lru_cache(None)
def expbound(p,up):
 q=V**3*2**26
 if up:r=S*q//(q+p)+1
 else:r=S*(q-p)//q
 for _ in range(26):r=r*r//S+int(up)
 return r

class Panel:
 def __init__(self,l,h,s,e):
  self.l=l;self.h=h;self.s=s;self.e=e
  assert l>=400 and l<=h and 0<=s<e<=V and not s<V//2<e
  self.big=s>=V//2
  self.rl=rl=V//h;self.ru=ru=ceildiv(V,l)
  self.cl=785398*(V**2)**2//(V**2+e*ru)**2
  self.cu=ceildiv(785510*(V**2)**2,(V**2+s*rl)**2)
  if not self.big:xl,xu=s,e
  else:xl,xu=V-e,V-s
  self.ml=min(V,max(0,xl-ru)*100//46)
  self.mu=min(V,ceildiv(xu*100,45))
  self.tail=ceildiv(8*M,l)
 def rlo(self,u):return expbound(self.cu*u*(u+self.ru),False)
 def rhi(self,l):return expbound(self.cl*l*(l+self.rl),True)
 def low(self,a,b):
  c=-self.rhi(V+self.rl)
  x=max(c,self.rlo(max(0,V-a))-S)
  y=max(c,self.rlo(max(0,V-a+self.ru if self.big else V-a-self.rl))-S)
  w=self.ml if self.big else self.mu
  return self.rlo(V+b)+(x*w+y*(V-w))//V-10**11
 def high(self,a,b):
  c=-self.rlo(V+self.ru)
  x=max(c,self.rhi(max(0,V-b))-S)
  y=max(c,self.rhi(max(0,V-b+self.rl if self.big else V-b-self.ru))-S)
  w=self.mu if self.big else self.ml
  return self.rhi(V+a)+(x*w+y*(V-w))//V+1+10**11
 def point(self,t):
  lo=S;hi=-S;x=t*100;u=self.dx
  for i in range(self.t):
   a=max(0,x-(i+1)*u);b=max(0,x-i*u)
   lo=min(lo,self.low(a,b))
   hi=max(hi,self.high(a,b))
  if t*self.l<10000:lo=min(lo,0);hi=max(hi,0)
  return lo,hi
 def set_params(self,t):
  self.t=t
  self.dx=ceildiv(self.ru,t)
  expbound.cache_clear()
  self.al=min(self.low(130000-400*(i+1),130000-400*i) for i in range(50))
  self.bu=max(self.high(893000-400*(i+1),893000-400*i) for i in range(48))
  self.au,self.x=min((self.point(t)[1],t)for t in range(1100,1301))
  self.bl,self.y=max((self.point(t)[0],t)for t in range(8740,8931))
  self.edges=[]
  z=[[(0,0)],[(0,1100)],[(0,8740)],[]]
  v=[[(INF,1300)],[],[(INF,30001)],[(INF,8930)]]
  for i in range(1,1101):
   a,b=self.point(i)
   z[0].append((-a,i));v[0].append((-b-eps,i))
  for i in range(1300,8741):
   a,b=self.point(i)
   z[1].append((min(0,b)-self.al,i))
   v[1].append((INF if a>=eps else min(0,a)-self.au-eps,i))
   z[3].append((0 if b<=-eps else max(0,b)+eps,i))
   v[3].append((max(0,a)-eps,i))
  for i in range(8930,24501,2):
   a,b=self.point(i)
   z[2].append((self.bu-a,i));v[2].append((self.bl-b-eps,i))
  for j in range(4):
   x=sorted(z[j]);y=sorted(v[j])
   left=[];r=-1
   for a,b in x:
    r=max(r,b)
    left.append((a,r))
   r=INF
   for i in reversed(range(len(y))):
    a,b=y[i];r=min(r,b);y[i]=(a,r)
   self.edges.append((left,y))
 def quant(self,P,j,z,w):
  x,y=self.edges[j]
  i=bisect_right(x,(z,INF))-1
  k=bisect_left(y,(w,-1))
  assert i>=0 and k<len(y),(j,z,w,P)
  return x[i][1],y[k][1]
 def boxes(self,P,high):
  s,t,j=(self.bl,self.bu,2) if high else (-self.au,-self.al,0)
  full=(s-eps)*P//S
  data=[]
  for k in range(ceildiv(t*P,S)):
   z,w=k*S//P,ceildiv((k+1)*S,P)
   a,b=self.quant(P,j,z,w);c,d=self.quant(P,j+1,z,w)
   assert 0<=a<=30000 and 0<b<=30001 and 0<c<=d<=30000
   if high:
    if not (c>=2500 and (b<=30000 or a>=15000)):return None
   else:
    if not (b<=1400 and c-b>=900 and d-a<=4600):return None
   data.append((a,b,c,d))
  return full,data
 def search(self,P):
  L,H=self.boxes(P,False),self.boxes(P,True)
  if L is None or H is None:return None
  l,ls=L;h,hs=H
  def admissible(a,b):
   before=sum(max(0,y-k)for x,k,y,m in ls[:l] if max(0,m-x)<=a)*10+(419 if a>=2700 else -1)*P
   through=sum(max(0,m-x)for x,k,y,m in ls if max(0,y-k)<=b)*10+680*P
   v=0
   for i,(x,k,y,m)in enumerate(hs):
    if i<h:v+=max(0,x-m)*10
    low=m
    if v>=through:break
   # min cap if the bound is attained at max d in several equal cells
   if v<through:low=max(row[3] for row in hs)
   v=0;upper=10000
   for x,k,y,m in hs:
    v+=max(0,k-y)*10
    if v>before:
     upper=x-b-self.tail;break
   upper=min(10000,upper)
   low=max(4000,low)
   if low>upper:return None
   cap=(low+upper)//2
   assert all(x>=cap+b+self.tail for x,k,y,m in hs) or 10*sum(max(0,k-y) for x,k,y,m in hs if x<cap+b+self.tail)<=before
   assert all(m<=cap for x,k,y,m in hs) or 10*sum(max(0,x-m) for x,k,y,m in hs[:h] if m<=cap)>=through
   return cap
  bins=[]
  a=0
  while a<4600:
   l1=a;r=4601
   while r-l1>1:
    b=(l1+r)//2
    if admissible(a,b) is not None:l1=b
    else:r=b
   if l1==a:return None
   bins.append((a,l1,admissible(a,l1)))
   a=l1
  return dict(key=[self.l,self.h,self.s,self.e],part=self.t-1,x=self.x,y=self.y,p=P,low=L,high=H,bins=bins)
def attempt(l,h,a,b):
 r=Panel(l,h,a,b)
 for parts in (1,2,3,4,6):
  r.set_params(parts)
  for p in (400,500,600,700,800,1000,1200,1400,1600,1800,2000,2400,3000,3500,4000):
   sol=r.search(p)
   if sol and len(sol["bins"])<=35:
    return sol
 return None
def boxes(lo,hi,x,y):
 data=attempt(lo,hi,x,y)
 if data:
  print('passed',lo,hi,x,y, 'parts',data["part"]+1,'P',data["p"],'bins',len(data["bins"]),flush=True)
  yield data
  return
 print('split',lo,hi,x,y,flush=True)
 assert y-x>10000
 md=(x+y)//2
 yield from boxes(lo,hi,x,md)
 yield from boxes(lo,hi,md,y)
def make(filename,intervals):
 with open(filename,'w')as f:
  for lo,hi in intervals:
   for u in (0,V//2):
    for d in boxes(lo,hi,u,u+V//2):
     f.write(json.dumps(d,separators=(',',':'))+'\n')
     f.flush()
if __name__=='__main__':
 make('cells.jsonl',[(400,440),(441,490),(491,600),(601,800),(801,1200),(1201,2500),(2501,9999)])

