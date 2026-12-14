"""Generate compressed hints and integer M intervals with narrowed axes.
The output is a schedule of computations. Each row is intended for separate checking
by the Lean kernel using the integer formulas, including every empty row.
Run with Python 3 and no dependencies. Coordinates are inclusive in M.
"""
import argparse
import csv
import sys
from collections import Counter
from functools import lru_cache
S=10**13
S0=(S,S)
Z=(0,0)
def add(x,y):
 return x[0]+y[0],x[1]+y[1]
def sub(x,y):
 return max(0,x[0]-y[1]),max(0,x[1]-y[0])
def least(x,y):
 return min(x[0],y[0]),min(x[1],y[1])
def most(x,y):
 return max(x[0],y[0]),max(x[1],y[1])
def widen(x,t):
 return max(0,x[0]-t),x[1]+t
def ratio(x,y):
 return min(S,x[0]*S//y[1]),min(S,x[1]*S//y[0]+1)
def mix(w,x,y):
 l=w[1] if x[0]<=y[0] else w[0]
 u=w[0] if x[1]<=y[1] else w[1]
 return (l*x[0]+(S-l)*y[0])//S,(u*x[1]+(S-u)*y[1])//S+1
def up(x,y):
 return (x+y-1)//y
def endIndex(a):
 return max([j for j,c in enumerate(a) if c] or [0])
def firstIndex(a):
 return next((j for j,c in enumerate(a) if c),len(a)-1)
def seek(f,m):
 l=0;u=m
 while l<u:
  k=(l+u)//2
  if f(k):u=k
  else:l=k+1
 return l
# A pair of integer searches per axis verifies the interval endpoints.
def chart(table,N):
 R,C,pl,pu,rmax,cmin,cmax=table
 cells=[]
 if not N:return []
 for e in range(N):
  x=e*pu//N;y=(e+1)*pu//N
  for x,y in ([(x,pl),(pl,y)] if x<pl<y else [(x,y)]):
   a=seek(lambda i:x<R[i+1][1],rmax)
   b=seek(lambda i:y<=R[i+1][0],rmax)
   c=max(cmin,seek(lambda i:x<C[i+1][1],cmax))
   d=seek(lambda i:y<=C[i+1][0],cmax)
   if R[a][1]>x or b!=rmax and R[b+1][0]<y or c!=cmin and C[c][1]>x or d!=cmax and C[d+1][0]<y:
    return []
   cells.append((x,y,a,b,c,d))
 return cells
# Match the nonnegative list costs and both empty alternatives of RWFast.
def charts(h,model,LA,HB,hints=None):
 I,J,K,d0,d1,cycle,loss,Low,High,A=model
 lo=Low[2];hi=High[2]
 L=chart(Low,LA)
 if not L:return 'low-chart'
 for p in L:
  x,y,a,b,c,d=p
  if b>=3*h+1 or b+8>J or c-b<d0 or d-a>d1:return 'low-test'
 H=chart(High,HB)
 if not H:return 'high-chart'
 if any(c<J for x,y,a,b,c,d in H):return 'high-test'
 R1=[0]*(d1+2);R2=[0]*(d1+2)
 S1=[0]*(3*h+4);S2=[0]*(3*h+4)
 for x,y,a,b,c,d in L:
  if y<=lo:R1[max(0,d-a)+1]+=(y-x)*max(0,c-b)
  R2[c-b]+=(y-x)*max(0,d-a)
 unk=min([a for x,y,a,b,c,d in H if b>=3*h+1]+[3*h+1])
 mm=min(a for x,y,a,b,c,d in H)
 mx=max(d for x,y,a,b,c,d in H)
 for x,y,a,b,c,d in H:
  S1[a+1]+=(y-x)*max(0,b-c)
  if y<=hi:S2[d]+=(y-x)*max(0,a-d)
 if max(map(sum,(R1,R2,S1,S2)))>=2**64-1: return 'capacity'
 if max(sum(i*u[b] for i,u in enumerate(A)) for b in (0,1))>=2**64-1:return 'capacity'
 for i in range(1,len(S1)):
  S1[i]+=S1[i-1];S2[i]+=S2[i-1]
 bef=0;aft=0
 for j in range(1,d1+1):
  bef+=R1[j]+A[j-1][0]*(j-1)
  aft+=R2[j]+A[j][1]*j
  lo0=J+d0-1;u=h+1
  while lo0<u:
   k=(lo0+u)//2
   if mx<=k or aft<=S2[k]:u=k
   else:lo0=k+1
  k=u
  if hints is not None: hints.append(k)
  x=k+j+8
  if x>K or x>J+cycle[j]:return 'gap'
  if not(x<=mm or x<=unk and S1[x]+loss<=bef):return 'stock'
  if not(mx<=k or aft<=S2[k]):return 'end'
 return 'ok'
# M in this function is the fixed-mode bit. L and U bound m+1.
@lru_cache(maxsize=6)
def prepare(h,L,U,M):
 R=[S0];D=[Z];sl=S;su=S
 for j in range(1,8*h+1):
  x,y=R[-1]
  z=(x*(L-j)//(L+j),up(y*(U-j),U+j))
  R.append(z);sl+=z[0];su+=z[1]
  if j<=4*h:D.append((x*(2*j)//(U+j),up(y*(2*j),L+j)))
 pu=max(0,su+up(R[-1][1]*(U-8*h-1),16*h+2)-h*S); pl=max(0,sl-h*S)
 p=(max(pl,M*S//2),min(pu,(1+M)*S//2))
 if p[0]>p[1]:return 'empty'
 pool=R[h+1]
 E=sub(S0,p) if M else p
 first=D[h+1];U0=least(first,E);firstUse=Z if M else sub(first,U0)
 lam=ratio(least(sub(E,first),pool),pool)
 rods=[Z]+D[h+1:];kind=[D[h-t] if t<h else Z for t in range(h+3)]
 chosen=[least(kind[t],sub(add(pool,R[h-(t+1)]),S0)) if 2<=t<h else Z for t in range(h+3)]
 cumul=[sub(S0,pool) if t<=2 else most(sub(S0,pool),R[max(0,h-t)]) for t in range(h+2)]
 target=[Z,first]+[widen(mix(lam,chosen[i-1],chosen[i-2*M]),2) for i in range(2,h+2)]+[Z]*(2*h-1)
 walk=[S0,S0]+[add(R[h+i],widen(mix(lam,cumul[i],cumul[i+1-2*M]),1)) for i in range(2,h+1)]+[add(S0,R[h+i]) for i in range(h+1,3*h+1)]
 mp=h//2
 if rods[mp][1]>=target[mp][0]:return 'center'
 for i in range(2,mp):
  if target[i][1]<=rods[i][0] or rods[i+1][1]<target[i+1][0]:continue
  for t in (i-1,i-2*M):
   if rods[i+1][1]+max(0,kind[t][1]-kind[t+1][0])+4>rods[i][0]:return 'rise'
 for i in range(mp,h+1):
  if rods[i][1]<target[i][0] or target[i+1][1]<=rods[i+1][0]:continue
  for t in (i-1,i-2*M):
   if rods[i][1]+chosen[t+1][1]+4>rods[i+1][0]+chosen[t][0]:return 'fall'
 nlo=2*L-1;nhi=2*U-1
 I=h//10;J=2*h//5;K=19*h//10;d0=up(9*h,100);d1=46*h//100
 cycle=[0]+[up(up(6*h,5)-1,d)*d+1 for d in range(1,d1+1)]
 spec=sum(cycle[:d0]); rc=sum(d*cycle[d] for d in range(1,d0))
 def pad(c):return (2*c*S//(nhi*nhi),up(2*c*S,nlo*nlo)+1) if c else Z
 loss=pad(rc)[1]+K*pad(spec)[1]
 N=3*h+1
 adj0=[Z]*N;adj1=[Z]*N;adj2=[Z]*N
 for d in range(1,d1+1):
  cd=cycle[d];k=J+cd
  if d0<=d:
   adj0[I]=add(adj0[I],pad(cd));adj2[I+d]=add(adj2[I+d],pad(cd));v=pad(d)
  else:v=(0,pad(d)[1])
  adj1[k]=add(adj1[k],v);adj2[J]=add(adj2[J],v)
 adj1[K]=add(adj1[K],(0,pad(spec)[1]));adj2[J]=add(adj2[J],(0,pad(spec)[1]))
 for i in range(N):
  if adj0[i][1]+adj1[i][1]>max(0,rods[i][0]-target[i][1]):return 'row'
  if adj2[i][1]>max(0,target[i][0]-rods[i][1]):return 'col'
 aux=[sub(D[h],U0)]+[sub(least(kind[t],sub(sub(S0,R[h-t]),pool)),firstUse if t==1 else Z) for t in range(1,h)]
 want=add(sub(E,R[h]),sub(E,R[h]));pft=Z;taken=[];fixed=[]
 for t in range(h):
  v=least(aux[t],sub(want,pft));pft=add(pft,aux[t]);taken.append(v);fixed.append(sub(aux[t],v))
  if t+M>d1 and fixed[-1][1] or 2*t+1>d1 and v[1]:return 'fit'
 A=[]
 for i in range(d1+1):
  z=taken[i//2] if i%2 else Z
  A.append(widen(add(fixed[i-M] if i>=M else Z,(z[0]//2,z[1]//2+1)),h))
 # Locate the turns with the same test as the certificate.
 def bisect_at(test,l,u):
  while l<u:
   k=(l+u)//2
   if test(k):u=k
   else:l=k+1
  return u
 def dl(i):return target[i][1]<rods[i][0]
 def dh(i):return rods[i][1]<target[i][0]
 al=bisect_at(lambda i:not dl(i),2,mp)-1
 ah=bisect_at(dh,2,mp)-1
 bl=bisect_at(lambda i:not dh(i),mp+1,h+2)-1
 bh=bisect_at(dl,mp+1,h+2)-1
 if not (1<=al<=ah<mp<=bl<=bh<=h+1 and (al==1 or dl(al)) and dh(ah+1) and dh(bl) and (bh==h+1 or dl(bh+1))):
  return 'bracket'
 for adj in (adj0,adj1,adj2):
  adj.insert(0,Z)
  for i in range(1,N+1):adj[i]=add(adj[i],adj[i-1])
 floor=walk[:]
 for i in range(al+1,ah+1):floor[i]=least(floor[i-1],walk[i])
 top=walk[:]
 for i in range(bl+1,bh+1):top[i]=most(top[i-1],walk[i])
 back=walk[:]
 for i in range(bh-1,bl-1,-1):back[i]=most(back[i+1],walk[i])
 lo=sub(sub(S0,floor[ah]),adj0[-1])
 hi=sub(sub(top[bh],S0),adj1[-1])
 net=[sub(sub(top[j-1],floor[min(j-1,ah)]),adj2[j]) if j>al+1 else Z for j in range(bh+2)]
 lowLast=bisect_at(lambda i:lo[1]<=net[i+1][0],al+1,bh)
 highFirst=bisect_at(lambda i:lo[0]<net[i+1][1],al+1,bh)
 if not(lowLast<=bh and highFirst<=bh and (lowLast==bh or lo[1]<=net[lowLast+1][0]) and (highFirst<=al+1 or net[highFirst][1]<=lo[0])):return 'ends'
 lowRows=[sub(sub(S0,floor[max(0,j-1)]),adj0[j]) for j in range(ah+1)]
 lowCols=[least(net[j],lo) for j in range(lowLast+1)]
 highRows=[sub(sub(top[bh],back[j-1]),adj1[j]) if j>bl+1 else Z for j in range(N+1)]
 highCols=[sub(add(top[max(0,j-1)],adj0[-1]),add(S0,adj2[j])) if j>=ah+1 else sub(net[j],lo) for j in range(bh+1)]
 Low=(lowRows,lowCols,*lo,ah,al+1,lowLast)
 High=(highRows,highCols,*hi,N,highFirst,bh)
 return I,J,K,d0,d1,cycle,loss,Low,High,A

def leftM(h):
 return max(2102,h*h*10**10//7853981634)
def rightM(h):
 return (h+1)**2*10**10//7853981633


def encode_boxes(rows):
 """Forty bits per box in a flat little-endian sequence."""
 result=0
 for j,(_,_,a,b,c,d) in enumerate(rows):
  if min(a,b,c,d)<0 or max(a,b)>=2048 or max(c,d)>=512:
   raise ArithmeticError(('box',a,b,c,d))
  result|=(a | b<<11 | c<<22 | d<<31)<<(40*j)
 return result

def hints_for(h,mode,L,U,count):
 model=prepare(h,L,U,mode)
 if count==0:
  if model!='empty':
   raise ArithmeticError(('nonempty',h,mode,L,U))
  return 0,0,0
 if isinstance(model,str):
  raise ArithmeticError((h,mode,L,U,count,model))
 caps=[]
 result=charts(h,model,count,count,caps)
 if result!='ok' or len(caps)!=46*h//100 or max(caps)>=512:
  raise ArithmeticError((h,mode,L,U,count,result))
 low=encode_boxes(chart(model[7],count))
 high=encode_boxes(chart(model[8],count))
 top=sum(k<<(9*i) for i,k in enumerate(caps))
 return low,high,top


def center(h):
 # The integer estimate is only a probe. The two end cases are
 # certified with the exact same outward-rounded recurrence as any leaf.
 k=(2*h+1)**2*10**10//(4*7853981634)
 for v in range(k-3,k+4):
  if prepare(h,v,v,1)!='empty' and prepare(h,v-1,v-1,1)=='empty':
   return v-int(prepare(h,v,v,0)=='empty'),v
 raise ArithmeticError(('center',h,k))

def best(h,l,r,mode,tries):
 data=prepare(h,l,r,mode)
 if isinstance(data,str):return 0 if data=='empty' else None
 for t in tries:
  if charts(h,data,t,t)=='ok':return t
 return None

def combine(h,mode,tries=(80,64,48), refines=(20,24,28,32,36,40,50,60,70,80)):
 left,right=leftM(h),rightM(h)
 lo,hi=center(h)
 a,b=(left,min(right,lo)) if mode==0 else (max(left,hi),right)
 result=[]
 if left<a:
  assert prepare(h,left,min(a-1,right),mode)=='empty'
  result.append((h,mode,left,min(a-1,right),0))
 if b>=a:
  i=a
  while i<=b:
   l=i-1;u=b;w=0
   while l<u:
    y=(l+u+1)//2
    t=best(h,i,y,mode,tries)
    if t is not None:l=y;w=t
    else:u=y-1
   if l<i:
    w=best(h,i,i,mode,refines+(128,160,240))
    if w is None:raise ArithmeticError(('single-fail',h,mode,i))
    l=i
   if w and refines:
    t=best(h,i,l,mode,[v for v in refines if v<w])
    if t:w=t
   result.append((h,mode,i,l,w))
   i=l+1
 if b<right:
  assert prepare(h,max(left,b+1),right,mode)=='empty'
  result.append((h,mode,max(left,b+1),right,0))
 return result


def emit(args,out,schedule):
 ledger=csv.writer(out,lineterminator='\n')
 ledger.writerow(['h','long','L','U','method','low','high','caps'])
 short=csv.writer(schedule,lineterminator='\n')
 short.writerow(['h','long','L','U','method'])
 counts=Counter()
 for h in range(args.first,args.last+1):
  for z in (0,1):
   nextM=leftM(h)
   for row in combine(h,z):
    if row[2]!=nextM or row[2]>row[3]:
     raise ArithmeticError(('hole',row,nextM))
    nextM=row[3]+1
    values=hints_for(*row)
    ledger.writerow(list(row)+[hex(t) for t in values])
    short.writerow(row)
    counts[row[4]]+=1
   if nextM!=rightM(h)+1:raise ArithmeticError(('end',h,z,nextM))
  out.flush()
  schedule.flush()
  if h%25==0:print('through',h,sum(counts.values()),'leaves',flush=True,file=sys.stderr)
 print(sum(counts.values()),'leaves',dict(sorted(counts.items())),file=sys.stderr)

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--first',type=int,default=40)
 p.add_argument('--last',type=int,default=399)
 p.add_argument('--schedule',default='_rw_narrow.csv')
 p.add_argument('--hints',default='_rw_narrow_hints.csv')
 arg=p.parse_args()
 with open(arg.schedule,'w',encoding='utf-8',newline='') as a,open(arg.hints,'w',encoding='utf-8',newline='') as b:
  emit(arg,b,a)

