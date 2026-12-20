#!/usr/bin/env python3
"""Exact checks of the elementary large-degree vortex enclosure and tail count."""
from fractions import Fraction as F
from math import isqrt
S = 10**11
PI_L = F(314159,100000)

def sqrt_box(x):
    assert x >= 0
    k = isqrt((x.numerator*S*S)//x.denominator)
    return F(k,S), F(k+1,S)

def cubert_hi(x):
    assert 0 <= x <= 64
    L,H = 0,4*S+1
    num,den=x.numerator,x.denominator
    while H-L>1:
        k=(L+H)//2
        if k**3*den <= num*S**3:
            L=k
        else:
            H=k
    return F(H,S)

def positive_universal_profile(n):
    # 81*[4 C0 C2 - |C1|^2], with e <= 10/81, and A=10.
    assert n >= 9
    import sympy as sy
    x,z=sy.symbols('x z')
    C0=8*x+9-sy.Rational(80,81)
    C1=28*x*x+30*x+10
    C2=4*x**4+16*x**3+28*x*x+24*x+8
    D=sy.expand(81*(4*C0*C2-C1**2))
    p=sy.Poly(sy.cancel((1+z)**5*D.subs(x,2*z/(1+z))),z)
    q=sy.Poly(D.subs(x,2+z),z)
    assert p.all_coeffs()==[117756,636,563848,468744,132220,12668]
    assert q.all_coeffs()==[10368,92032,299568,434716,294072,117756]
    print("UNIVERSAL_PROFILE_POLYNOMIAL PASS")

def check(N=180,K=6, J=128):
    R=F(7,4); E=F(10,N*N)
    x=R*R-1
    B=x**4/(x**3+E*(1+x))
    assert B > F(128,63) and B > (R*F(13,16))**2
    assert F(10)/(2*x*F(13,16)) < 3
    assert 24*F(1,8)==3
    c0,c1,c2=F(1,2),F(4),F(88+8*K)
    for k in range(K):
        a=1+(R-1)*F(k,K); b=a+(R-1)/K
        D=(b-a)/a
        x=a*a-1; y=b*b-1
        H=E*(1+y)
        W=min(y,cubert_hi(F(4,27)*H),H/(x*x) if x else F(10))
        diag=a*a-2-2*W
        off=a*a-1-W
        supm,supp=F(0),F(0)
        for j in range(J):
            lo,hi=F(2*j,J),F(2*(j+1),J)
            min1=0 if lo<=1<=hi else min((1-lo)**2,(1-hi)**2)
            min2=(1+lo)**2
            mid=(min1+min2)/2+diag
            sl,su=sqrt_box(((min1-min2)/2)**2+off*off)
            gmin=mid-su
            gplus=mid+sl
            vminus=sqrt_box(-gmin)[1] if gmin<0 else F(0)
            vplus=sqrt_box(-gplus)[1] if gplus<0 else F(0)
            c0+=4*D*(vminus+vplus)/(PI_L*J)
            c1+=F(4,J)*(int(gmin<0)+int(gplus<0))
            supm=max(supm,vminus);supp=max(supp,vplus)
        c1+=4*D*(supm+supp)/PI_L
    print("TAIL_C0_C1_C2",float(c0),float(c1),c2)
    assert c0+(c1+1)/N+c2/(N*N)<1
    print("ALL_DEGREE_TAIL PASS FROM",N,"bound_at_N",float(c0+(c1+1)/N+c2/(N*N)))
    return c0,c1,c2

if __name__=="__main__":
    positive_universal_profile(9)
    check()
