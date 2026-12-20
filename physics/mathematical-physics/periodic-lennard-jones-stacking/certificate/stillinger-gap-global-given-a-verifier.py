import functools as ft
from fractions import Fraction as R
S=10**17
def I(a,b=None):
    return (R(a),R(a if b is None else b))
def plus(*args):
    return (sum(x[0] for x in args),sum(x[1] for x in args))
def scale(a,x):
    return (min(a*x[0],a*x[1]),max(a*x[0],a*x[1]))
def mul(x,y):
    ts=[p*q for p in x for q in y]
    return (min(ts),max(ts))
def absup(x):return max(abs(x[0]),abs(x[1]))
def extrema(x,y):return (x[0],y[1])
al,au=R('0.7720'),R('0.7722')
gl,gu=R('0.8158'),R('0.8172')
ZL,ZU=R('0.80'),R('0.83')
PP=I(878,879); cc=I('1.22474','1.22475')
ar1=I(au**-12,al**-12); ar2=I(au**-6,al**-6); ap3=I(al**3,au**3)
for l,u,x in [(cc[0],cc[1],R(3,2))]:
    assert l*l<x<u*u
q=R(1,100)
C=lambda s:4*R(6,5)**s/(s-1)
@ft.lru_cache(None)
def F(s,z,offset,D=False):
    N=96 if D else 32
    P,Q=z.numerator,z.denominator
    Q2=Q**2;b=3*Q2
    n=b**s
    clip=lo=hi=0
    for i in range(-N,N+1):
        for j in range(-N,N+1):
            raw=b*(i*i+i*j+j*j)+3*P*P
            sh=Q2*(3*(i+j)+1)
            a1=(raw+sh*offset)**s
            if D:
                a2=(raw+sh)**s
                T0=n*S//a1;T1=n*S//a2
                lo+=T0-T1-1;hi+=T0-T1+1
            else:
                T0=n*S//a1;lo+=T0;hi+=T0+1
    if D:
        err=R(4,3)*(2*s+3)*R(5,4)**(2*s+2)*R(1,N)**(2*s)
        return max(R(0),R(lo,S)-err),R(hi,S)+err
    err=R(8,2*s-2)*R(5,4)**(2*s)*R(1,N)**(2*s-2)
    return R(lo,S),R(hi,S)+err
def band(s,z1,z2,offset,D=False):
    return F(s,z2,offset,D)[0],F(s,z1,offset,D)[1]
def prim(z1,z2,offset,D=False):
    b7=band(7,z1,z2,offset,D);b4=band(4,z1,z2,offset,D)
    return mul(I(12*z1,12*z2),plus(scale(-1,mul(ar1,b7)),mul(ar2,b4)))
def sec(z1,z2,offset):
    b7=band(7,z1,z2,offset);b4=band(4,z1,z2,offset)
    b8=band(8,z1,z2,offset);b5=band(5,z1,z2,offset)
    return plus(mul(ar1,plus(scale(-12,b7),mul(I(168*z1*z1,168*z2*z2),b8))),
        mul(ar2,plus(scale(12,b4),mul(I(-96*z2*z2,-96*z1*z1),b5))))
def jum(z1,z2):
    return plus(mul(ar1,band(6,z1,z2,0,True)),scale(-2,mul(ar2,band(3,z1,z2,0,True))))
def pure_grad(g,n):
    u=mul(mul(PP,cc),ap3)
    for m in range(1,8):
        u=plus(u,scale(m,prim(m*g,m*g,int(m%n!=0))))
    tail=(12*al**-12 * C(7)*ZL**-11 / (9*7**9) + 12*al**-6 * C(4)*ZL**-5 / (3*7**3))
    return u[0]-tail,u[1]+tail
def dec(v):return float(v)

def local(sz,z1,z2,which):
    return band(sz,z1,z2,which)
def phi(z,which):
    return plus(mul(ar1,local(6,z,z,which)),scale(-2,mul(ar2,local(3,z,z,which))))
def checkgrid(l,u,n,fn,op):
    l,u=R(l),R(u)
    return op(fn(l+(u-l)*i/n,l+(u-l)*(i+1)/n) for i in range(n))
Pbound=mul(PP,mul(cc,ap3))
for e in [0,1]:
    assert F(7,R(1),e)[0] > au**6*F(4,R(1),e)[1]
max_s=R(20)
pos_u=max(checkgrid(1,3,100,lambda l,u:prim(l,u,e)[1],max) for e in [0,1])
Ctail=16*al**-6*R(13,9)**4
assert pos_u<max_s and Ctail/3**5<max_s
L=R(3,4)
Cforce=10*max_s + Ctail*L**-5*R(5,4)/(3*3**3)
# Integer max-index-three shell exactly, followed by the radius >=(4/5)k bound for k>=4.
Z=sum(R(1,(i*i+i*j+j*j)**4) for i in range(-3,4) for j in range(-3,4) if i or j)
Z+=R(8,6)*R(5,4)**8/R(3)**6
assert Z<10
core=(12*au**-12-12*al**-6*(L**6+10*L**14))*L**-13
assert core>36*Cforce+Pbound[1]
small_jump=phi(R('0.30'),1)[1]-phi(R('0.10'),1)[0] + R('0.30')*(Pbound[1]+9*Cforce)
assert small_jump<0
m1=checkgrid('.10','.60',100,lambda l,u:prim(l,u,1)[1],max)+Pbound[1]+9*Cforce
assert m1<0
# Once all gaps exceed .60, m>=5 force tail has z>=3.
far60=9*max_s+Ctail*R(3,5)**-5/(3*4**3)
m2=checkgrid('.60','.77',85,lambda l,u:prim(l,u,1)[1],max)+Pbound[1]+far60
assert m2<0
# Once all gaps exceed .77, m>=4 force tail has z>3.
far77=5*max_s+Ctail*R('0.77')**-5/(3*3**3)
m3=checkgrid('.77','.80',60,lambda l,u:prim(l,u,1)[1],max)+Pbound[1]+far77
assert m3<0
# When all gaps >=.8, far pairs spanning the large gap have z>=1.63>1/a_l, hence force positive.
us=checkgrid('.83','1.3',94,lambda l,u:prim(l,u,1)[0],min)+Pbound[0]
assert us>0 and R('1.3')*al>1
for k,v in [('pressure low',Pbound[0]),('pressure high',Pbound[1]),('upper positive plane [1,3]',pos_u),
 ('positive force per M²',Cforce),('negative core per k^13',core),('finite .1->.3 clamp gain upper',small_jump),
 ('derivative upper .10,.60',m1),('derivative upper .60,.77',m2),('derivative upper .77,.80',m3),
 ('derivative lower .83,1.3',us)]:
    print(k,float(v))
