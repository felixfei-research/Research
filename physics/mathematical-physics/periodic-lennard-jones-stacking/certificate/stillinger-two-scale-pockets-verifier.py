from fractions import Fraction as R
from math import isqrt
B=R('14.316')
Pu=878*R('1.22474')
tau=R('0.27')
f=lambda y:(R(1,3)+y*y)**(-6)
df=lambda y:-12*y*(R(1,3)+y*y)**(-7)
assert tau*tau>R(1,39)
assert f(tau)-tau*df(tau)<=f(R(0))
def G(y):
 return f(y) if y>=tau else f(tau)+(y-tau)*df(tau)
S=10**9
def sqrtup(x):
 y=(x.numerator*S*S+x.denominator-1)//x.denominator
 z=isqrt(y); return R(z+(z*z<y),S)
def bnd(u,v,y,z):
 C=3*v**(-12)+3*v**(-12)*G(z/u)+(3*z)**(-12)
 return (C-2*sqrtup(B*C) if C>=B else -B)+Pu*u*u*y
assert (R(1,2)*(R(3,10)**(-12))-2*B)>472
assert Pu*R('.65')**2*R('1.1')-B>472
for ai,ax in [('.65','.715'),('.86','1.11'),('1.34','1.37')]:
 pile=[(R(ai),R(ax),R('.1'),R('1.1'),0)]
 cut=0;verified=0; minlow=R(9999);maxdep=0
 while pile:
    l,u,b,t,d=pile.pop();v=bnd(l,u,b,t)
    if v>472:
       minlow=min(minlow,v);verified+=1;maxdep=max(maxdep,d);continue
    cut+=1
    if d>=30:raise Exception([f'{float(x):.9g}' for x in [l,u,b,t,v]])
    if u-l >= t-b:
       m=(l+u)/2;pile.extend([(l,m,b,t,d+1),(m,u,b,t,d+1)])
    else:
       m=(b+t)/2;pile.extend([(l,u,b,m,d+1),(l,u,m,t,d+1)])
 print(ai,ax,'verified',verified,'tightest rational lower',float(minlow),'max depth',maxdep)
