"""Exact polynomial Gaussian moment check for the strict Hermite gap at p=4."""
from fractions import Fraction

def add(*ps):
    ans={}
    for p in ps:
        for k,v in p.items(): ans[k]=ans.get(k,0)+v
    return ans

def scale(p,c):
    return {k:c*v for k,v in p.items()}

def mul(p,q):
    return add(*({(i+k,j+l):a*b} for (i,j),a in p.items() for (k,l),b in q.items()))

def moment(n):
    if n%2: return 0
    v=1
    for i in range(1,n,2): v*=i
    return v

def expectation(p):
    return sum(v*moment(i)*moment(j) for (i,j),v in p.items())

fx={(2,0):1,(0,0):-1}
fy={(0,2):1,(0,0):-1}
ff=mul(fx,fy)
wx=add({(1,3):1,(1,1):-3},scale(ff,-1))
wy=add({(3,1):1,(1,1):-3},scale(ff,-1))
A=add(mul(fx,fx),mul(fy,fy))
D=add(mul(fx,wx),mul(fy,wy))
J=add(mul(wx,wx),mul(wy,wy))
G=[[expectation(mul(x,y)) for y in (A,D,J)] for x in (A,D,J)]
assert G==[[128,-32,1344],[-32,560,-6720],[1344,-6720,115968]]
b=Fraction(1,64)
H=add(A,scale(D,2*b),scale(J,b*b))
assert expectation(mul(H,H))==Fraction(8330117,65536)<128
assert 2*expectation(mul(mul(fx,fx),mul(fx,fx)))==120
print('PASS: exact Gaussian moment matrix and strict rational order-four gap')
