#!/usr/bin/env python3
"""Exact candidate corona closure. Coordinates are in Z[zeta_10]. No floating decisions."""
from collections import defaultdict,deque,Counter
from fractions import Fraction

import json,hashlib
Z=(0,0,0,0);ONE=(1,0,0,0);ZETA=(0,1,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    c=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for k in range(6,3,-1):
        x=c[k];c[k]=0
        # zeta^4=zeta^3-zeta^2+zeta-1
        for j,v in enumerate((-1,1,-1,1)):c[k-4+j]+=x*v
    return tuple(c[:4])
P=[ONE]
for j in range(1,10):P.append(mul(P[-1],ZETA))
assert mul(P[-1],ZETA)==ONE and P[5]==neg(ONE)
PHI=add(P[1],P[9]);TAU=sub(PHI,ONE)
assert mul(PHI,TAU)==ONE
def conj(a):
    r=Z
    for j,x in enumerate(a):r=add(r,tuple(x*u for u in P[-j%10]))
    return r
# t=(kind,apex,left order, right order). Acute kind0, obtuse kind1.
def kids(t):
    kind,a,b,c=t
    aa,bb,cc=[mul(PHI,x) for x in (a,b,c)]
    if kind==0:
        p=add(mul(TAU,a),c)
        return [(0,bb,cc,p),(1,p,bb,aa)]
    q=add(mul(TAU,b),a);r=add(mul(TAU,b),c)
    return [(1,r,cc,aa),(1,q,r,bb),(0,r,aa,q)]
def normalize(center,patch):
    kind,a,b,c=center
    d=P.index(sub(b,a));inv=P[-d%10]
    p=lambda x:mul(inv,sub(x,a))
    c1=p(c)
    if c1==P[(1 if kind==0 else 3)]:
        f=p
    else:
        assert conj(c1)==P[(1 if kind==0 else 3)]
        f=lambda x:conj(p(x))
    def transform(t):
        k,a,b,c=t;return (k,f(a),f(b),f(c))
    newcenter=transform(center)
    assert newcenter==(kind,Z,ONE,P[(1 if kind==0 else 3)])
    ts=tuple(sorted(set(transform(t) for t in patch)))
    assert newcenter in ts
    return (newcenter,ts)
def checktiles(ts):
    # Ensure each is correct prototile geometry in the same length unit.
    for k,a,b,c in ts:
        assert sub(b,a) in P and sub(c,a) in P
        d=P.index(sub(b,a));v=mul(P[-d%10],sub(c,a))
        assert v==P[1 if k==0 else 3] or conj(v)==P[1 if k==0 else 3]
def graphcheck(ts):
    # Each shared exact whole edge has two incidents at most.
    d=defaultdict(list)
    for t in ts:
        k,a,b,c=t
        for x,y in ((a,b),(b,c),(c,a)):d[tuple(sorted((x,y)))].append(t)
    assert all(len(l)<=2 for l in d.values())
    return d

