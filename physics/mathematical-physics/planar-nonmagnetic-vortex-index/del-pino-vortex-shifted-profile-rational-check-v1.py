#!/usr/bin/env python3
"""Exact positivity for the two shifted profile subsolutions."""
import sympy as S
u,z=S.symbols('u z')
choices=[
    (9,S.Rational(7,20),5,
     [688324,828396,-2014361,-2845949,-4794515,272713,13472160,7814560],
     [(0,1),(1,S.Rational(3,2)),(S.Rational(3,2),2)]),
    (10,S.Rational(3,10),7,
     [25350,44590,-73865,-106967,-219707,-8869,943292,682276],
     [(0,2)]),
]
for n,d,A,coeff,intervals in choices:
    R=1+d*(u-1)
    H=u**3+u**2+u+1+A*R
    L=2/u-d/(2*R)-S.diff(H,u)/(2*H)
    E=4*(R*(S.diff(L,u)+L**2)+d*L)/(n*n*d**3)+(A*R*(u-1)-1)/(R*H)
    poly=S.Poly(S.cancel(E*u*u*R*H*H),u)
    denom,p=poly.clear_denoms()
    assert denom>0 and p.all_coeffs()==coeff
    assert intervals[0][0]==0 and intervals[-1][1]==2
    for i,(a,b) in enumerate(intervals):
        assert a<b and (i==0 or intervals[i-1][1]==a)
        q=S.Poly(S.cancel((1+z)**7*p.as_expr().subs(u,(a+b*z)/(1+z))),z)
        assert q.degree()==7 and min(q.all_coeffs())>0
    q=S.Poly(p.as_expr().subs(u,2+z),z)
    assert q.degree()==7 and min(q.all_coeffs())>0
    print("SHIFTED_PROFILE_CERTIFIED",n)
