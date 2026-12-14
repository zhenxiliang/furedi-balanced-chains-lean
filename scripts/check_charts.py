#!/usr/bin/env python3
"""Check the inequalities in Section 8 on the supplied tables.

Reads the finite charts as data. Does not call their search algorithm.
No dependency of Lean, no floating point and no large external packages.
"""
import json,re,sys
from functools import lru_cache
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from article_checks import exp_guard, S
V=10**6
E=S//100000
T=10000
lean=HERE.parent/'lean'
def ceil(a,b):return -(-a//b)
def load_tall():
    s=(lean/'DWTall.lean').read_text()
    low,high=s.split("def lowTall :")[1].split("def highTall :")
    def box(text):
        q=text.split('table := [')[1].split(']')[0]
        return [list(map(int,p.split(','))) for p in re.findall(r'⟨([0-9,]+)⟩',q)]
    bins=(lean/'DWHigh.lean').read_text()
    return dict(p=400,low=(32,box(low)),high=(20,box(high)),bins=box(bins.replace('bins := [','table := [')))

def tall():
    def interval(a,b):
        def lo(k):return exp_guard(785399*k*(k+1),10**14,False)
        def hi(k):return exp_guard(785240*k*k,10**14,True)
        return (lo(T+b)+max(-hi(T),lo(max(0,T+1-a))-S),
                hi(T+a)+max(-lo(T+1),hi(max(0,T-1-b))-S))
    return (1188,1204,8810,8835),interval(1188,1204)+interval(8810,8835),lambda x:interval(max(0,x-1),x)

def medium(row):
    l,u,a,b=row['key']
    large=a>=V//2
    assert 400<=l<=u<=9999 and 0<=a<b<=V and (large or b<=V//2)
    dl,du=V//u,ceil(V,l)
    cl=785398*V**4//(V*V+b*du)**2
    cu=ceil(785510*V**4,(V*V+a*dl)**2)
    r,s=(V-b,V-a) if large else (a,b)
    zlo=min(V,100*max(0,r-du)//46)
    zhi=min(V,ceil(s*100,45))
    assert zlo<=zhi
    @lru_cache(None)
    def rank(x,upper):
        x=max(0,x)
        return exp_guard(cl*x*(x+dl) if upper else cu*x*(x+du),V**3,upper)
    def edge(x,y,upper):
        ext=rank(V+(x if upper else y),upper)
        cut=x if not upper else y
        sat=-rank(V+(du if upper else dl),not upper)
        t1=max(sat,rank(V-cut,upper)-S)
        shift= (dl if upper else du) if large else -(du if upper else dl)
        t2=max(sat,rank(V-cut+shift,upper)-S)
        z=(zhi if large==upper else zlo)
        return ext+(z*t1+(V-z)*t2)//V+(10**11+1 if upper else -10**11)
    def envelope(x,width,num):
        intervals=[(max(0,x-(i+1)*width),max(0,x-i*width))for i in range(num)]
        return (min(edge(c,d,False)for c,d in intervals),max(edge(c,d,True)for c,d in intervals))
    @lru_cache(None)
    def focus(t):
        count=row['part']+1
        left,right=envelope(t*100,ceil(du,count),count)
        if t*l<T:left,right=min(left,0),max(0,right)
        return left,right
    assert 0<row['x']<=30000 and 0<row['y']<=30000
    al=envelope(130000,400,50)[0]
    au=focus(row['x'])[1]
    bl=focus(row['y'])[0]
    bu=envelope(893000,400,48)[1]
    return (1100,1300,8740,8930),(al,au,bl,bu),focus

def check(row):
    if 'key' in row:
        ix,val,point=medium(row)
        jump=ceil(80000,row['key'][0])
        extra=(420,680)
    else:
        ix,val,point=tall()
        jump=8;extra=(480,610)
    a0,a1,b0,b1=ix
    al,au,bl,bu=val
    p=row['p']
    assert al<=au<0<bl<=bu and p>0
    def limits(t,high,goal):
        # None denotes saturation, the zero prefix is represented by (0,0).
        if t==0:return (0,0)
        if t>30000:return None
        l,r=point(t)
        if goal:
            if t<=a0:return (0,0)
            if t>=b1:return None
            assert a1<=t<=b0
            if high:return (0,0) if r<=-E else (max(0,l)-E,max(0,r)+E)
            return None if l>=E else (min(0,l)-au-E,min(0,r)-al)
        if high:
            if t<=b0:return (0,0)
            assert b1<=t
            return (bl-r-E,bu-l)
        if t>=a1:return None
        assert t<=a0
        return (-r-E,-l)
    for high,name in enumerate(('low','high')):
        full,cells=row[name]
        assert (bu if high else -al)*p<=len(cells)*S
        assert full*S<=(bl-E if high else -au-E)*p and 0<=full<=len(cells)
        for j,(a,b,c,d) in enumerate(cells):
            assert 0<=a<=b and 0<=c<=d<=30000 and a<=30000 and b>0 and d>0
            if high:assert c>=2500 and (b<=30000 or a>=15000)
            else:assert b<=1400 and c-b>=900 and d-a<=4600
            for goal,(x,y) in enumerate(((a,b),(c,d))):
                left=limits(x,high,goal)
                right=limits(y,high,goal)
                assert left is not None and left[1]*p<=j*S,(name,j,x,'before')
                assert right is None or (j+1)*S<=right[0]*p,(name,j,y,'after')
    k,L=row['low'];g,H=row['high']
    last=0
    for left,right,cap in row['bins']:
        end=cap+right+jump
        assert 0<=left<=last<right<=4600 and 4000<=cap<=10000 and end<=15000
        last=right
        before=sum(max(0,c-b) for a,b,c,d in L[:k] if max(0,d-a)<=left)
        through=sum(max(0,d-a) for a,b,c,d in L if max(0,c-b)<=right)
        early=sum(max(0,b-c) for a,b,c,d in H if a<end)
        late=sum(max(0,a-d) for a,b,c,d in H[:g] if d<=cap)
        bonus=extra[0] if left>=2700 else 0
        assert all(a>=end for a,b,c,d in H) or 10*early+p<=10*before+p*bonus
        assert all(d<=cap for a,b,c,d in H) or 10*through+p*extra[1]<=10*late
    assert last==4600
    return len(L),len(H),len(row['bins'])

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    rows=[json.loads(s) for s in (HERE/'cells.jsonl').read_text().splitlines()]
    start=400;phase=0;old=None
    for row in rows:
        l,u,x,y=row['key']
        assert (start,phase)==(l,x) and (old is None or old==u)
        old=u;phase=y
        if y==V:start=u+1;phase=0;old=None
        print('PASS',l,u,x,y,check(row))
    assert start==10000 and phase==0 and len(rows)==21
    print('PASS h >= 10000',check(load_tall()))
