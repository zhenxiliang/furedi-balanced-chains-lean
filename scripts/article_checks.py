#!/usr/bin/env python3
"""Independent small integer calculations for the printed estimates in §§5, 7, 8.

These are a convenience for readers. The Lean proof does not invoke Python.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
S=10**18
if not __debug__:raise ValueError('Assertions must be enabled')

def first():
    M=256
    F=Q(4**M,2*comb(2*M,M))**2
    def corr(t,c):return Q(t)+Q(1,4)+Q(20,640*t+c)
    assert 7853981633*corr(M,160)<=F*10**10<=7853981634*corr(M,161)
    for c in [160,161]:
        # The numerator has degree at most five, so six points suffice.
        for t in range(6):
            num=((2*t+1)**2*corr(t+1,c)-4*(t+1)**2*corr(t,c))*4*(640*t+c)*(640*t+640+c)
            assert num==(-115200 if c==160 else 960*t-114479)
    assert 960*M>=114479
    for k,b,l in [(4,Q(13,50),3),(5,Q(11,200),3),(10,Q(1,50),5)]:
        assert Q(17,640)*Q(12400,44)**l<=b**2*comb(124,k)
    print('Central ratio anchor, polynomial identities and single-rank load bounds: OK')

def exp_guard(p,q,upper):
    q*=2**26
    t=S*q//(p+q)+1 if upper else S*max(0,q-p)//q
    for _ in range(26):t=t*t//S+int(upper)
    return t

def signs(tall):
    h0=10000 if tall else 400
    if tall:
        D,C0,C1,B0,B1,E0,E1,F0,F1=1,785240,785399,157048,157131,1570,1571,2466,2468
        left,full=1189,1201
        rising=[1203,1861,2837,4177,5753,7177,8098,8541,8718,8783,8806,8811]
        falling=[8834,8846,8881,8984,9308,10001]
        inner=[1500,1776,2184,2770,3570,4570,5400]
        extras=[8799,9300,9650,9900,10000]
        slopes=[(8796,8812),(11189,11203),(1165,1190),(18811,18834)]
    else:
        D,C0,C1,B0,B1,E0,E1,F0,F1=25,781470,785510,156294,158400,1562,1571,2440,2468
        left,full=1125,1250
        rising=[1300,1883,2749,3954,5423,6847,7862,8398,8629,8719,8752,8764,8765]
        falling=[8930,8942,8978,9089,9455,10025]
        inner=[1500,1777,2189,2784,3601,4628,5400]
        extras=[8750,9187,9551,9806,9975,10000]
        slopes=[(8675,8900),(11125,11300),(1045,1260),(18765,18930)]
    a=Q(7853981633,10**10)*Q(h0,h0+1)**2
    M=Q(127,100)*h0*h0
    b=Q(7853981634,10**10)*(1+Q(26,100)/M)
    ratio=4*h0/M
    assert a>=Q(C0,10**6) and b/(1-ratio**2)<=Q(C1,10**6)
    assert 2*a>=Q(B0,10**5) and 2*b/(1-ratio)<=Q(B1,10**5)
    den_low=1-ratio*(4*h0+1)/M
    den_high=1+1/M
    assert 2*a/den_high>=Q(E0,1000) and 2*b/den_low<=Q(E1,1000)
    assert 4*a*a/den_high>=Q(F0,1000) and 4*b*b/den_low<=Q(F1,1000)
    def lo(u):return exp_guard(C1*u*(u+D),10**14,False)
    def hi(l):return exp_guard(C0*l*l,10**14,True)
    def gap(l,u):return B0*l*lo(u)//10**9, B1*u*hi(l)//10**9+1
    def diff(l,u):
        return (E0*lo(u)//1000-F1*u*(u+D)*hi(l)//10**11-1,
                E1*hi(l)//1000+1-F0*l*l*lo(u)//10**11)
    def pairs(arr):return zip(arr,arr[1:])
    def check(arr,positive):
        for x,y in pairs(arr):
            a,b=gap(10000+x,10000+y)
            c,d=gap(max(0,10000-y),10000+2*D-x)
            yield c-b if positive else a-d
    assert hi(10000)+hi(10000-left-D)<=S
    assert lo(10000+D)+lo(10000-full)>=S
    assert gap(10000,10000+left)[0]>=S//2
    assert min(check(rising,True))>=S//10000
    assert min(check(falling,False))>=S//10000
    assert min(check(inner,True))>=(7 if tall else 5)*S//100
    assert diff(*slopes[0])[1]<=0
    assert diff(*slopes[1])[1]<=-S//2
    assert diff(*slopes[2])[0]>=3*S//2
    assert diff(*slopes[3])[0]>=-S//2
    for l,u in pairs(extras):
        m,n=gap(l,u)
        assert 7*S//10<=m<=n<=8*S//10
    assert lo(10000+D)*100>=45*S and hi(10000)*100<=46*S
    assert gap(10000,10000+D)[1]<=S
    # Surplus for large rods, subdividing the interval to avoid loss.
    for l in range(25000,31000,100):
        assert gap(l,l+100)[0]>=S//1000
    assert Q(35,100)*Q(left-D,10000)**2-Q(1,h0**2)>=Q(48 if tall else 42,10000)
    assert Q(4,10)*Q(full,10000)*Q(full+D,10000)+Q(1,10*h0)<=Q(61 if tall else 68,10000)
    print('Signs, reserves and volume, h >=',h0,': OK')
if __name__=='__main__':
    first()
    signs(False)
    signs(True)
