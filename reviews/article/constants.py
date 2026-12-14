"""Independent constants audit, paper §§3,5,6,7. Only integer/rational operations before printing."""
from math import comb as C, isqrt
from fractions import Fraction as F
def sup(q):
    q=F(q)
    return F(isqrt(q.numerator*10**100//q.denominator)+1,10**50)
def ehi(x):
    """e^-x, x positive, with (1+x/2^50)^(-2^50) upwards."""
    unit=10**540
    y=F(1)/(1+F(x,2**50))
    a=y.numerator*unit//y.denominator+1
    for _ in range(50):a=a*a//unit+1
    return F(a,unit)
def loglo(x):
    assert x>0
    if x<1:return -loglo(1/x)-F(1,10**35)
    a=(x-1)/(x+1)
    a=F(a)
    last=520
    assert 2*a**(2*last+1)/((2*last+1)*(1-a*a))<F(1,10**35)
    return sum(2*a**(2*k+1)/(2*k+1) for k in range(last))
def I(a,b):return a*loglo(a/b)+(1-a)*loglo((1-a)/(1-b))
def test(label,val,bound,lower=False):
    print(label,format(float(val),'.14g'),'>' if lower else '<',float(bound), 'OK' if ((val>bound) if lower else (val<bound)) else 'FAIL')
    assert ((val>bound) if lower else (val<bound)),label
def c(u,i):return sup(F(1,C(u,i)))
n=121
test('L245a',F('.43')*I(F('.95'),F(1,8)),F('.76'),True)
test('L245b',F('.43')*F('60.5')*I(F('.05'),F(1,8)),F('.76'),True)
test('L250',n*2**(n-1)*(F(n*n,2)*ehi(F('.82')*n)+ehi(F('.76')*n)),F(1,2))
test('L263', (F('.49')+F('.7')/11)/F('.43'),F('1.3'))
j=54
test('L267',56*sup((j-1)/F('.43'))*sum(C(j,i) for i in range(7))/2**j,F('.000002'))
u,v=53,61
n=u/F('.43')
test('L278', 1+2*(sum(c(v,i) for i in range(1,6))+v*c(v,6)),F('1.34'))
for b in [2,6]:
    test(f'L285({b})',F('1.34')*sup(F('.41')*n)*(sum(c(u,k) for k in range(b,12))+u*c(u,12)+sum(c(u,k) for k in range(7,12))),F('.35' if b==2 else '.006'))
test('L287',sup(F('.41')*n)*(sum(c(u,k)*(c(v,k-1)+c(v,k)) for k in range(2,7))+u*c(u,7)*(c(v,6)+c(v,7))),F('.031'))
n=279
test('L390',4*n**6*2**n*ehi(F('.85')*n),F('.1'))
n=3000;u=v=1320
test('L409',2*sup(n)*n**20*ehi(F('.0968')*n),1)
test('L413',1+F(5,u-4)+F(30*u,(u-4)*(u-5)),F('1.027'))
test('L417',2*n**56*ehi(F('.30')*n),1)
test('L424',4+4*c(v,1)+4*c(v,2)+2*v*c(v,3),F('4.3'))
test('L428',(F('1.03')*c(u,5)+F('4.3')*(sum(c(u,k) for k in range(6,10))+u*c(u,10)))*sup(C(u,4)),F('.10'))
test('L432',(c(u,5)**2+F('4.3')*(sum(c(u,k)**2 for k in range(6,10))+u*c(u,10)**2))*C(u,5),F('1.1'))
test('L438',F('1.15')*sup(F('.85')*n**3/C(u,4))+F('1.7')*n**3/(3*C(u,5)),F('.492'))
a=124;n=F(100*a,44);om=sup(F(17,640)*n**3)
test('L463a',om*c(a,4),F(13,50)); test('L463b',om*c(a,5),F(11,200)); test('L465a',n*om*c(a,10),F(1,50)); test('L465b',c(a,1),F(1,10))
n=53
test('L517',5*n**3*2**n*ehi(n),F('.5'))
M=256
A=F(4**M,2*C(2*M,M))**2
D=lambda s,x:x+F(1,4)+F(20,640*x+s)
lo,hi=F('0.7853981633'),F('0.7853981634')
test('L558a',A-lo*D(160,M),0,True)
test('L558b',hi*D(161,M)-A,0,True)
# degree <=5, so check six points for the two polynomial identities
for s in (160,161):
    for x in range(6):
        v=((2*x+1)**2*D(s,x+1)-4*(x+1)**2*D(s,x))*4*(640*x+s)*(640*x+640+s)
        assert v==(-115200 if s==160 else 960*x-114479)
test('L568',lo*2102,40**2,True)
test('L569a',1/hi-F('.26')/40**2,F('1.27'),True)
test('L569b',F(41,40)**2/lo,F('1.34'))
test('L586a',38*39/(F('1.34')*40**2),F('.69'),True)
test('L586b',1/F('1.34'),F('.74'),True)
test('L586c',ehi(F('.69')),F('.51'))
test('L586d',ehi(F('.74')),F('.48'))
