"""Independent check of §9. Integer intervals and ordinary sums. No imported project code."""
from inventories import base
from collections import Counter
from math import comb
import csv,re,sys
assert __debug__
S=10**13
ONE=(S,S)
O=(0,0)
stats=Counter()
observed={}
def scan():
 expected=[]
 for h in range(40,400):
  code=(base/f'lean/MIPart{h}.lean').read_text()
  for mode in (0,1):
   l=max(2102,10**10*h*h//7853981634);u=10**10*(h+1)**2//7853981633
   pos=l
   w='true' if mode else 'false'
   ids=[]
   for tag,x,y,kind,j,k,nums in re.findall(r'private theorem (v\d+_\d+_\d+) : Certified '+str(h)+' '+w+r' (\d+) (\d+) := Certified\.(vacant|active) (\d+) (\d+) (.*)',code):
    assert tag==f'v{h}_{mode}_{len(ids)}'
    ids.append(tag)
    assert x==j and y==k and int(x)==pos<=int(y)
    pos=int(y)+1
    if kind=='active':
     corners=nums.split(' ')
     assert corners[-2:]==[tag+'_a',tag+'_b'] and len(corners)==6
     assert tag+'_a : admissible '+f'{h} {w} {x} {y} := by decide +kernel' in code
     assert tag+'_b : precise '+f'{h} {w} {x} {y} '+' '.join(corners[:4])+' := by decide +kernel' in code
     n,ra,rb,rs=[int(a,0) for a in corners[:4]]
    else:
     assert nums=='(by decide +kernel)'
     n=ra=rb=rs=0
    expected.append((h,mode,int(x),int(y),n,ra,rb,rs))
   assert pos==u+1
   assert re.findall(r'v'+str(h)+'_'+str(mode)+r'_\d+',code.split('theorem height'+str(h)+' :')[1])==ids
 from_csv=lambda name:[tuple(int(e,0) for e in t) for t in list(csv.reader((base/f'scripts/{name}.csv').read_text().splitlines()))[1:]]
 assert expected==from_csv('_rw_narrow_hints') and [t[:5] for t in expected]==from_csv('_rw_narrow')
 return expected
def up(x,y):return -(-x//y)
def minus(x,y):return (max(0,x[0]-y[1]),max(0,x[1]-y[0]))
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
def sm(x,y):return (min(x[0],y[0]),min(x[1],y[1]))
def big(x,y):return (max(x[0],y[0]),max(x[1],y[1]))
def inc(x,r):return (max(0,x[0]-r),x[1]+r)
def series(h,c,L,U):
 # Use one-step widths with integral floor and ceiling, and a gap evaluated before each step.
 cut=8*h
 assert cut<L-1
 R=[ONE];D=[O]
 l=u=S
 a=b=S
 for i in range(1,cut+1):
  if i<=4*h:D.append((2*i*l//(U+i),up(2*i*u,L+i)))
  l=l*(L-i)//(L+i);u=up(u*(U-i),U+i)
  if i<=4*h:R.append((l,u))
  a+=l;b+=u
 tail=up(u*(U-cut-1),2*cut+2)
 p=(max(a-h*S,c*S//2),min(max(0,b+tail-h*S),(c+1)*S//2))
 return R,D,p
def check(row,diagnose=False,ceil_only=False,arbitrary=False,loose=False):
 h,c,L,U,N,low_code,high_code,caps=row
 R,D,p=series(h,c,L,U)
 if p[0]>p[1]:
  assert N==0
  stats['vacant']+=1
  return
 assert N>0
 stats['active']+=1
 chooseup=(lambda x,y:up(x,y)) if ceil_only else (lambda x,y:x//y+1)
 P0=R[h+1]; E=minus(ONE,p) if c else p
 s1=D[h+1];usedzero=sm(s1,E)
 Z=sm(P0,minus(E,s1))
 lam=(min(S,(S*Z[0])//P0[1]),min(S,chooseup(S*Z[1],P0[0])))
 def avg(x,y,err):
  a=(S*y[0]+min(lam[0]*(x[0]-y[0]),lam[1]*(x[0]-y[0])))//S
  b=chooseup(S*y[1]+max(lam[0]*(x[1]-y[1]),lam[1]*(x[1]-y[1])),S)
  return (max(0,a-err),b+err)
 def rawtype(t):return D[h-t] if 0<=t<h else O
 def selected(t):
  if t<2 or t>=h:return O
  return sm(rawtype(t),minus(plus(P0,R[h-t-1]),ONE))
 def cum(t):
  lower=minus(ONE,P0)
  if t<=2:return lower
  return big(lower,R[max(0,h-t)])
 extent=3*h+1
 original=[O]+D[h+1:4*h+1]
 main=[O,s1]+[avg(selected(i-1),selected(i-2*c),2) for i in range(2,h+2)]+[O]*(2*h-1)
 assert len(main)==len(original)==extent
 Y=[ONE,ONE]+[plus(R[h+i],avg(cum(i),cum(i+1-2*c),1)) for i in range(2,h+1)] +[plus(ONE,R[h+i]) for i in range(h+1,3*h+1)]
 assert len(Y)==extent
 j0=h//2
 def guaranteed(i):return original[i][1]<main[i][0]
 def forbidden(i):return main[i][1]<original[i][0]
 assert guaranteed(j0)
 for i in range(2,h+1):
  a,b=original[i];f,g=original[i+1]
  if i<j0:
   if main[i][1]<=a or guaranteed(i+1):continue
   stats['rise-by-difference']+=1
   for t in (i-1,i-2*c):
    assert a-g+min(0,rawtype(t+1)[0]-rawtype(t)[1])>=4
  else:
   if guaranteed(i) or main[i+1][1]<=f:continue
   stats['fall-by-difference']+=1
   for t in (i-1,i-2*c):
    if selected(t)!=rawtype(t) or selected(t+1)!=rawtype(t+1):stats['fall-unfilled']+=1
    assert b-f+selected(t+1)[1]-selected(t)[0]<=-4
 # Tighter sign bracketing via a direct scan. No bisection.
 a0=max([i for i in range(2,j0) if forbidden(i)]+[1])
 a1=next(i for i in range(2,j0+1) if guaranteed(i))-1
 b0=max(i for i in range(j0,h+2) if guaranteed(i))
 b1=min([i-1 for i in range(j0+1,h+2) if forbidden(i)]+[h+1])
 assert 1<=a0<=a1<j0<=b0<=b1<=h+1
 stats['nontrivial a']+=a1>a0
 stats['nontrivial b']+=b1>b0
 # Reservations, both branches and actual amount formulas
 I=h//10;J=2*h//5;K=19*h//10;d0=up(9*h,100);d1=46*h//100;T=up(6*h,5)
 C=[0]+[1+d*up(T-1,d) for d in range(1,d1+1)]
 assert all(T<=C[d]<T+d and (C[d]-1)%d==0 for d in range(1,d1+1))
 assert I+8<=J and J>=6
 sigma=sum(C[:d0]);tau=sum(d*v for d,v in enumerate(C[:d0]))
 assert 0<sigma<=tau<h**3
 def pad(x):
  assert 0<x<h**3
  return (2*x*S//(2*U-1)**2,up(2*x*S,(2*L-1)**2)+1)
 loss=pad(tau)[1]+K*pad(sigma)[1]
 receive=[O]*extent;donate=[O]*extent;goals=[O]*extent
 for d in range(1,d1+1):
  if d>=d0:
   receive[I]=plus(receive[I],pad(C[d]))
   goals[I+d]=plus(goals[I+d],pad(C[d]))
   need=pad(d)
  else:need=(0,pad(d)[1])
  donate[J+C[d]]=plus(donate[J+C[d]],need)
  goals[J]=plus(goals[J],need)
 rare=(0,pad(sigma)[1])
 donate[K]=plus(donate[K],rare)
 goals[J]=plus(goals[J],rare)
 for idx in [j for j in range(extent) if receive[j][1]+donate[j][1]+goals[j][1]>0]:
  assert receive[idx][1]+donate[idx][1]<=minus(original[idx],main[idx])[0]
  assert goals[idx][1]<=minus(main[idx],original[idx])[0]
  if receive[idx][1]:assert idx<=a0
  if donate[idx][1]:assert b1<idx
  if goals[idx][1]:assert a1<idx<=b0
 # Smallest residual labels first, including t=0
 extra=minus(E,R[h]);extra=plus(extra,extra)
 acc=O;fixed=[];paired=[]
 for t in range(h):
  if t==0:resid=minus(D[h],usedzero)
  else:
   resid=sm(rawtype(t),minus(ONE,plus(R[h-t],P0)))
   if t==1 and not c:resid=minus(resid,minus(s1,usedzero))
  x=sm(resid,minus(extra,acc));acc=plus(acc,resid)
  y=minus(resid,x);fixed.append(y);paired.append(x)
  assert (t+c<=d1 or not y[1]) and (2*t+1<=d1 or not x[1])
 ad=[]
 for d in range(d1+1):
  p=paired[d//2] if d%2 else O
  q=fixed[d-c] if d>=c else O
  ad.append(inc(plus(q,(p[0]//2,chooseup(p[1],2))),h))
 # Build prefixes with ordinary integer sums and three clamped extrema of Y.
 def prefix(z):
  a=b=0;r=[O]
  for x,y in z:
   a+=x;b+=y;r.append((a,b))
  return r
 rv=prefix(receive);dv=prefix(donate);gv=prefix(goals)
 assert max(rv[-1][1],dv[-1][1],gv[-1][1])<2**64-1
 def clamp(x,y,minimize):
  part=Y[x:y+1]
  low=min if minimize or arbitrary else max
  high=max if not minimize or arbitrary else min
  return low(u for u,v in part),high(v for u,v in part)
 def valley(i):
  if i<a0:return Y[i]
  return clamp(a0,min(i,a1),True)
 def peak(i):
  if i<b0:return Y[i]
  return clamp(b0,min(i,b1),False)
 def postpeak(i):
  if i>b1:return Y[i]
  return clamp(max(i,b0),b1,False)
 lowN=minus(minus(ONE,valley(a1)),rv[-1]);hiN=minus(minus(peak(b1),ONE),dv[-1])
 def axis(high,target,k):
  if not k:return O
  z=k-1
  if not target:
   if high:
    if z<=b0:return O
    return minus(minus(peak(b1),postpeak(z)),dv[k])
   return minus(minus(ONE,valley(z)),rv[k])
  if z<=a0:return O
  if high and z>=a1 and not loose:
   return minus(plus(peak(z),rv[-1]),plus(ONE,gv[k]))
  together=minus(minus(peak(z),valley(z)),gv[k])
  return minus(together,lowN) if high else sm(together,lowN)
 def decode(code,high):
  low,top=hiN if high else lowN
  assert 0<low<=top<=S
  cuts=sorted(set([top*i//N for i in range(N+1)]+[low]))
  assert len(cuts) in (N+1,N+2)
  r=[]
  for left,right in zip(cuts,cuts[1:]):
   code,w=divmod(code,1<<40)
   a,b,d,e=w%2048,(w>>11)%2048,(w>>22)%512,w>>31
   assert 1<=a<=b<=extent and 1<=d<=e<=b1
   if not high:
    assert b<=a1 and d>=a0+1 and b+8<=J and d-b>=d0 and e-a<=d1
   else:assert d>=J and a>=b0+1
   # An axis is exhausted after its largest possible index. For goals, a definite
   # crossing of the number assigned to lows lets us tighten the support.
   assert axis(high,False,a)[1]<=left
   if b<(extent if high else a1):assert right<=axis(high,False,b+1)[0]
   assert axis(high,True,d)[1]<=left
   if e<b1:
    sat=not high and axis(False,True,e+1)[0]>=lowN[1]
    # The direct min can lose a bound on saturation. Use total prefix before the min.
    if not high and e>a0 and minus(minus(peak(e),valley(e)),gv[e+1])[0]>=lowN[1]:sat=True
    if not sat:assert right<=axis(high,True,e+1)[0]
   if not high:lo=max(d-b,0);up=max(e-a,0)
   else:lo=max(a-e,0);up=max(b-d,0)
   r.append((right<=low,right-left,lo,up,a,b,e))
  assert code==0
  return r
 smtab=decode(low_code,False);bgtable=decode(high_code,True)
 stats['low boxes']+=len(smtab);stats['high boxes']+=len(bgtable)
 # Ordinary additions only. Check every end condition directly rather than using packed words.
 def sums(vec):
  ans=[];v=0
  for w in vec:
   v+=w;ans.append(v)
  assert v<2**64-1
  observed['largest packed cost']=max(observed.get('largest packed cost',0),v)
  return ans
 m0=sums([d*val[0] for d,val in enumerate(ad)])
 m1=sums([d*val[1] for d,val in enumerate(ad)])
 dmin=[0]*(d1+2);dmax=[0]*(d1+2)
 smin=[0]*(extent+2);smax=[0]*(extent+2)
 for full,w,lo,hi,a,b,e in smtab:
  if full:dmin[hi+1]+=lo*w
  dmax[lo]+=hi*w
 first=min(a for _,_,_,_,a,b,e in bgtable)
 skipped=min([a for _,_,_,_,a,b,e in bgtable if b==extent]+[extent])
 last=max(e for _,_,_,_,a,b,e in bgtable)
 for full,w,lo,hi,a,b,e in bgtable:
  if full:smin[e]+=lo*w
  smax[a+1]+=hi*w
 dmin,dmax,smin,smax=[sums(x) for x in (dmin,dmax,smin,smax)]
 for d in range(1,d1+1):
  caps,k=divmod(caps,512)
  x=k+d+8
  assert J+d0-1<=k<=h+1 and x<=min(J+C[d],K)
  stats['caps']+=1
  if first<x:
   assert x<=skipped
   margin=dmin[d]+m0[d-1]-loss-smax[x]
   assert margin>=0
   obs=(margin,h,c,L,U,d)
   observed['min first']=min(obs,observed.get('min first',obs))
   stats['first (9.2)']+=1
  if k<last:
   margin=smin[k]-dmax[d]-m1[d]
   assert margin>=0
   obs=(margin,h,c,L,U,d)
   observed['min second']=min(obs,observed.get('min second',obs))
   stats['second (9.2)']+=1
 assert caps==0
if __name__=='__main__':
 rows=scan()
 count=0
 for j,t in enumerate(rows):
  try:check(t,ceil_only='--ceil' in sys.argv,arbitrary='--independent' in sys.argv,loose='--loose' in sys.argv)
  except AssertionError as exc:
   count+=1
   if count<=6:
    import traceback
    print('failure',t[:5]);traceback.print_exc()
   if len(sys.argv)==1:break
  if not j%500:print('completed through',j,flush=True)
 print('failures',count)
 print(stats);print(observed)
 assert not count
