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
for n in (2,3):
    low=pure_grad(gl,n); high=pure_grad(gu,n)
    print('BRACKET',n,list(map(dec,low)),list(map(dec,high)))
    assert low[1]<0<high[0]
near=sec(ZL,ZU,1)[0]
Ms={m:max(absup(sec(m*ZL,m*ZU,j)) for j in (0,1)) for m in range(2,8)}
T12=al**-12*(12*C(7)+168*C(8))*ZL**-12
T6=al**-6*(12*C(4)+96*C(5))*ZL**-6
Hess2=sum(m**2*Ms[m] for m in Ms)+T12/(9*7**9)+T6/(3*7**3)
Sum3=sum(m**3*Ms[m] for m in Ms)+T12/(8*7**8)+T6/(2*7**2)
kappa=near-Hess2
print('CURVATURE first, tail, kappa, weighted cubic',dec(near),dec(Hess2),dec(kappa),dec(Sum3))
assert kappa>0
R2=absup(prim(2*gl,2*gu,0,True))
R3=12*3*gu*(al**-12*F(7,3*gl,0,True)[1]+al**-6*F(4,3*gl,0,True)[1])
Q3=jum(3*gl,3*gu)[1]
Q4=al**-12*F(6,4*gl,0,True)[1]+2*al**-6*F(3,4*gl,0,True)[1]
wall=-Q3/2-Q4*(2-q)/(1-q)**2
# sum_{m>=3}(m²/3)q^(m-3) <= 31/10;
# sum_{m>=3}(m²(m-1)/3)q^(m-3) <= 63/10;
# use leading summands and ratio 8q for all further.
# Exact rational upper sums via moment identities
M0=1/(1-q); M1=q/(1-q)**2; M2=q*(1+q)/(1-q)**3; M3=q*(1+4*q+q*q)/(1-q)**4
S1=(M2+6*M1+9*M0)/3
S2=(M3+8*M2+21*M1+18*M0)/3
Dlt=(2*R2+R3*S1)/kappa
JR=2*R2+R3*S2
pen=2*Dlt*JR+Dlt**2 * Sum3/8
res=2*JR+Dlt*Sum3
drop=res**2/(2*kappa)
result=wall-pen-drop
print('J bounds J2prime J3prime J3up J4ABS',*[dec(z) for z in [R2,R3,Q3,Q4]])
print('RESULT wall(ideal common gamma_H),delta, JR,reference_error, residual L2/sqrt(wall), optimal decrease, final',*[dec(z) for z in [wall,Dlt,JR,pen,res,drop,result]])
assert kappa > 4016
assert Dlt < R(6112,10**9)
assert wall > R(15850,10**10)
assert pen < R(3033,10**10)
assert drop < R(3271,10**10)
assert result > R(95,10**8)
