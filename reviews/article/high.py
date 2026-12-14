"""Exact cross-check of §8. Source data directly from the .lean tables, rechecked against JSON."""
from inventories import base
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from math import floor,ceil
import re,json
assert __debug__
S=10**18
wide=False
@lru_cache(None)
def exponential(x,upper):
 assert isinstance(x,Q) and x>=0
 power=26 if not wide else 47
 N=S if not wide else 10**40
 g=x.numerator;q=x.denominator<<power
 cell=(N*q//(q+g)+1) if upper else (N*max(q-g,0)//q)
 for _ in range(power):cell=cell*cell//N+int(upper)
 return Q(cell,N)
M=10**6
B=10**4
def signs(h):
 tall=h==10000
 eps=Q(1,h)
 C=tuple(map(Q,('0.785240','0.785399','1.57048','1.57131','1.570','1.571','2.466','2.468') if tall else ('0.781470','0.785510','1.56294','1.584','1.562','1.571','2.440','2.468')))
 a,b,g0,g1,j0,j1,k0,k1=C
 m=Q('1.27')*h*h
 l=Q('0.7853981633')*Q(h,h+1)**2
 u=Q('0.7853981634')*(1+Q('0.26')/m)
 eta=4*h/m
 gamma=1-eta*(4*h+1)/m;Gamma=1+1/m
 assert a<=l and u/(1-eta**2)<=b
 assert g0<=2*l<=2*u/(1-eta)<=g1
 assert j0<=2*l/Gamma<=2*u/gamma<=j1
 assert k0<=4*l*l/Gamma<=4*u*u/gamma<=k1
 def Rlo(x):return exponential(b*x*(x+eps),False)
 def Rhi(x):return exponential(a*x*x,True)
 def G(l,r):return g0*l*Rlo(r),g1*r*Rhi(l)
 def H(v):
  x,y=[Q(w,B) for w in v]
  return (j0*Rlo(y)-k1*y*(y+eps)*Rhi(x),j1*Rhi(x)-k0*x*x*Rlo(y))
 if tall:
  empty,full=1189,1201
  pos=[1203,1861,2837,4177,5753,7177,8098,8541,8718,8783,8806,8811]
  neg=[8834,8846,8881,8984,9308,10001]
  brackets=[1188,1204,8810,8835]
  slope=[(8796,8812),(11189,11203),(1165,1190),(18811,18834)]
  vol=[48,61]
 else:
  empty,full=1125,1250
  pos=[1300,1883,2749,3954,5423,6847,7862,8398,8629,8719,8752,8764,8765]
  neg=[8930,8942,8978,9089,9455,10025]
  brackets=[1100,1300,8740,8930]
  slope=[(8675,8900),(11125,11300),(1045,1260),(18765,18930)]
  vol=[42,68]
 assert empty-B*eps>=brackets[0] and pos[0]<=brackets[1] and pos[-1]-B*eps>=brackets[2] and neg[0]<=brackets[3]
 assert neg[-1]>=B+B*eps and pos[0]-2*B*eps>=full
 l,f=Q(empty,B),Q(full,B)
 assert Rhi(1)+Rhi(1-l-eps)<1<Rlo(1+eps)+Rlo(1-f)
 assert G(1,1+l)[0]>=Q(1,2)
 def difference(x,y,positive):
  x=Q(x,B);y=Q(y,B)
  rr=G(1+x,1+y)
  cc=G(max(Q(0),1-y),1-x+2*eps)
  return cc[0]-rr[1] if positive else rr[0]-cc[1]
 def mingap(cuts,positive):return min(difference(x,y,positive) for x,y in zip(cuts,cuts[1:]))
 gap1, gap2=mingap(pos,True),mingap(neg,False)
 assert min(gap1,gap2)>Q(1,B)
 reservegap=mingap([1500,1777,2189,2784,3601,4628,5400],True)
 assert reservegap>Q(1,20)
 assert slope[0][0]<=B-pos[0]-B*eps and slope[0][1]>=B-empty+B*eps
 assert slope[1][0]<=B+empty and slope[1][1]>=B+pos[0]
 assert slope[2][0]<=B-neg[0]-B*eps and slope[2][1]>=B-pos[-1]+B*eps
 assert slope[3][0]<=B+pos[-1] and slope[3][1]>=B+neg[0]
 slopes=[H(v)[int(i<2)] for i,v in enumerate(slope)]
 assert slopes[0]<=0 and slopes[1]<=-Q(1,2) and slopes[2]>=Q(3,2) and slopes[3]>=-Q(1,2)
 highAvail=min(G(Q(x,100),Q(x+1,100))[0] for x in range(250,310))
 assert highAvail>Q(1,1000)
 assert Q(45,100)<Rlo(1+eps) and Rhi(1)<Q(46,100)
 assert G(1,1+eps)[1]<1
 # One shared simple grid for the short supplementary types at both thresholds
 extra=[G(Q(x,1000),Q(x+1,1000)) for x in range(875,1000)]
 assert min(r[0] for r in extra)>=Q(7,10) and max(r[1] for r in extra)<=Q(8,10)
 vlo=Q('.35')*(l-eps)*l-eps**2
 vhi=Q('.40')*f*(f+eps)+eps/10
 assert Q(vol[0],B)<vlo<=vhi<Q(vol[1],B)
 # C_d<=T+d-1 and T=ceil(1.3h), hence C_d+d<2.22h
 assert Q('2.3')*Q('.46')<Q('1.1')
 assert Q('1.1')*Q(9,25)*1000<h and Q(4*9,25*h*h)<Q(1,10**5)
 print('h',h,'gaps',float(gap1),float(gap2),'reserve',float(reservegap), 'H',list(map(float,slopes)),'high',float(highAvail),'vol',float(vlo),float(vhi))
if __name__=='__main__':
 for h in (400,10000):signs(h)
def parse_data():
 def rows(text):return [list(map(int,z.split(','))) for z in re.findall(r'⟨([\d,]+)⟩',text)]
 def index(s,k):return int(re.search(r'\b'+k+r' := (\d+)',s)[1])
 files=sorted((base/'lean').glob('PCase[0-9]*.lean'))
 assert len(files)==21
 charts=[]
 for path in files:
  s=path.read_text()
  key=re.search(r'panel := ⟨(\d+),(\d+),(\d+),(\d+),(false|true)⟩',s)
  keyv=list(map(int,key.groups()[:4]))
  assert (key[5]=='true')==(keyv[2]>=500000)
  r=dict(key=keyv,x=index(s,'x'),y=index(s,'y'),part=index(s,'pieces'))
  for k in ['low','high']:
   g=re.search(r'\b'+k+r' := ⟨(\d+),(\d+),\[(.*?)\]⟩',s,re.S)
   assert int(g[1])==r.setdefault('p',int(g[1]))
   r[k]=[int(g[2]),rows(g[3])]
  r['bins']=rows(s.split('bins := [')[1].split(']')[0])
  charts.append(r)
 assert charts==[json.loads(z) for z in (base/'scripts/cells.jsonl').read_text().splitlines()]
 assert [c['p'] for c in charts]==[2400,2000,2400,2400,2400,2400,2000,2400,1800,1800,2000,2400,3000,2400,1800,2000,3000,700,800,500,500]
 pair=(400,0)
 for r in charts:
  l,u,x,y=r['key']
  assert pair==(l,x) and l<=u and x<y<=M
  if x:assert last==u
  last=u;pair=(u+1,0) if y==M else (l,y)
 assert pair==(10000,0)
 s=(base/'lean/DWTall.lean').read_text();w=(base/'lean/DWHigh.lean').read_text()
 r={}
 for k in ['low','high']:
  g=s.split('def '+k+'Tall : Atlas where')[1].split(']')[0]
  assert index(g,'parts')==r.setdefault('p',400)
  r[k]=[index(g,'whole'),rows(g)]
 r['bins']=rows(w.split('bins := [')[1].split(']')[0])
 assert [r['low'][0],len(r['low'][1]),r['high'][0],len(r['high'][1]),len(r['bins'])]==[32,34,20,21,23]
 assert [index(w,i) for i in ['jump','lo','hi']]==[8,480,610]
 charts.append(r)
 return charts
def hull(parts):return (min(a for a,b in parts),max(b for a,b in parts))
def psi(c):
 if 'key' not in c:
  def bound(i,j):
   Rlo=lambda x:exponential(Q('0.785399')*max(0,x)*(max(0,x)+1)/B**2,False)
   Rhi=lambda x:exponential(Q('0.785240')*max(0,x)**2/B**2,True)
   return (Rlo(B+j)+max(-Rhi(B),Rlo(B+1-i)-1),Rhi(B+i)+max(-Rlo(B+1),Rhi(B-1-j)-1))
  return (1188,1204,8810,8835),bound(1188,1204)+bound(8810,8835),lambda t:bound(t-1,t)
 L,U,P,Q1=c['key']
 across=P>=M//2
 assert across or Q1<=M//2
 dl=Q(M//U,M);du=Q(ceil(Q(M,L)),M)
 p=Q(P,M);q=Q(Q1,M)
 xmin,xmax=(1-q,1-p) if across else (p,q)
 lamlo=max(0,min(1,Q(floor((xmin-du)/Q('.46')*M),M)))
 lamhi=min(1,Q(ceil(xmax/Q('.45')*M),M))
 a=Q(floor(785398/(1+q*du)**2),M)
 b=Q(ceil(785510/(1+p*dl)**2),M)
 @lru_cache(None)
 def R(x,upper):
  x=max(Q(0),x)
  return exponential((a*x*(x+dl) if upper else b*x*(x+du)),upper)
 def value(x,y):
  x=max(x,Q(0));y=max(y,Q(0))
  def limits(upper):
   r=R(1+x if upper else 1+y,upper)
   sat=-R(1+du if upper else 1+dl,not upper)
   base=1-y if upper else 1-x
   shifted=base+(dl if upper else du) if across else base-(du if upper else dl)
   a1=max(sat,R(base,upper)-1);a2=max(sat,R(shifted,upper)-1)
   cand=[r+a1*lam+a2*(1-lam) for lam in [lamlo,lamhi]]
   return Q(floor(max(cand)*S)+1,S)+Q(1,10**7) if upper else Q(floor(min(cand)*S),S)-Q(1,10**7)
  return (limits(False),limits(True))
 @lru_cache(None)
 def endpoint(t):
  parts=c['part']+1
  step=Q(ceil(du*M/parts),M)
  h=Q(t,B)
  intervals=[value(h-(j+1)*step,h-j*step) for j in range(parts)]
  if t*L<B:intervals.append((0,0))
  return hull(intervals)
 valley=hull([value(Q(t,B),Q(t+4,B)) for t in range(1100,1300,4)])[0]
 peak=hull([value(Q(t-4,B),Q(t,B)) for t in range(8930,8740,-4)])[1]
 return (1100,1300,8740,8930),(valley,endpoint(c['x'])[1],endpoint(c['y'])[0],peak),endpoint
def check(c,stat):
 (al,ar,bl,br),(amin,amax,bmin,bmax),bound=psi(c)
 assert amin<=amax<0<bmin<=bmax
 eps=Q('0.00001')
 P=c['p']
 def estimate(t,H,G,lower):
  # lower=True: need lower bound for cumulative count through the supplied right endpoint.
  if t==0:return 0
  if t>30000:
   assert H and not G and lower and t==30001
   return 1
  if not G and not H:
   if t>=ar and lower:return 1
   assert t<=al
   l,r=bound(t)
   return -r-eps if lower else -l
  if not G and H:
   if t<=bl:return 0
   assert t>=br
   l,r=bound(t)
   return bmin-r-eps if lower else bmax-l
  if t<=al:return 0
  if t>=br and lower:return 1
  assert ar<=t<=bl
  l,r=bound(t)
  if H:
   if r<=-eps:return 0
   return max(0,l)-eps if lower else max(0,r)+eps
  else:
   if l>=eps and lower:return 1
   return min(0,l)-amax-eps if lower else min(0,r)-amin
 def verify(k):
  H=k=='high';full,table=c[k]
  massMin,massMax=(bmin-eps,bmax) if H else (-amax-eps,-amin)
  assert 0<full<=massMin*P<=massMax*P<=len(table)
  for j,(a,b,g,e) in enumerate(table):
   stat[k+' boxes']+=1
   assert 0<=a<=b<=30001 and 0<=g<=e<=30000
   if H:assert g>=2500 and (b<=30000 or a>=15000)
   else:assert b<=1400 and g-b>=900 and e-a<=4600
   for s,t,G in ((a,b,False),(g,e,True)):
    assert estimate(s,H,G,False)<=Q(j,P),(H,G,s,t,j,P)
    assert estimate(t,H,G,True)>=Q(j+1,P),(H,G,s,t,j,P)
  return full,table
 Fl,low=verify('low');Fh,high=verify('high')
 L=c['key'][0] if 'key' in c else 10000
 vmin,vmax=(Q('.0042'),Q('.0068')) if L<10000 else (Q('.0048'),Q('.0061'))
 last=0
 for s,t,k in c['bins']:
  stat['bins']+=1
  assert s==last<t<=4600 and 4000<=k<=10000
  last=t
  E=k+t+ceil(Q(80000,L))
  assert E<=15000
  U1=0;U2=0;L1=0;L2=0
  for j,(a,b,g,e) in enumerate(low):
   lo=max(g-b,0);hi=max(e-a,0)
   if hi<=s and j<Fl:L1+=lo
   if lo<=t:U2+=hi
  for j,(a,b,g,e) in enumerate(high):
   lo=max(a-e,0);hi=max(b-g,0)
   if a<E:
    assert b!=30001
    U1+=hi
   if e<=k and j<Fh:L2+=lo
  if any(a<E for a,b,g,e in high):
   stat['U1 tests']+=1
   margin=Q(L1-U1,B*P)+(vmin if s>=2700 else 0)-eps
   assert margin>=0
   margins[1]=min(margins[1],margin)
  if any(e>k for a,b,g,e in high):
   stat['U2 tests']+=1
   margin=Q(L2-U2,B*P)-vmax
   assert margin>=0
   margins[2]=min(margins[2],margin)
 assert last==4600
if __name__=='__main__':
 charts=parse_data()
 for wide in [False,True]:
  exponential.cache_clear()
  stat=Counter()
  margins=[0,1,1]
  for j,c in enumerate(charts):
   check(c,stat)
   if j%6==0:print('complete chart',j,flush=True)
  print('larger precision check',wide,stat,'min(8.6) margins',margins[1:])
