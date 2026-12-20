
from fractions import Fraction as Q
from math import isqrt
B=Q("14.316"); P=878*Q("1.22474"); E=Q(472); c=Q(".27"); b=Q(1,3)
def f(y):return (b+y*y)**-6
def fp(y):return -12*y*(b+y*y)**-7
def G(y):return f(y) if y>=c else f(c)+(y-c)*fp(c)
def Gp(y):return fp(y) if y>=c else fp(c)
assert f(c)-c*fp(c)<=f(0) and 39*c*c>=1
A=[]
for j in range(14,43):
 y=Q(j,100)
 # denominators and rational inequality only; no real-valued search in verifier
 g,d=G(2*y),Gp(2*y)
 tau=next((Q(k,10000) for k in range(2*j*100,3*j*100+1)
           if 12*(3*y)**-13-3*d>=12*Q(k,10000)**-13),None)
 assert tau is not None
 if 13*((3*y)**-12-tau**-12)+3*(g-2*y*d)>0: continue
 A.append(((3*y)**-12+3*g, -36*(3*y)**-13+6*d,y,tau))
print('Valid supporting planes:',[(float(y),float(tau)) for _,_,y,tau in A])
def sqrtup(x):
 S=10**10
 return Q(isqrt(x.numerator*S*S//x.denominator)+1,S)
def lower(a0,a1,h0,h1):
 y=h1/a0
 d=(3+3*G(y)+max((3*y)**-12,max(k+q*(y-y0) for k,q,y0,_ in A)))*a1**-12
 return P*a0*a0*h0 + (d-2*sqrtup(B*d) if d>B else -B)
def verify(a0,a1):
 stack=[(Q(a0),Q(a1),Q(".1"),Q("1.1"),0)]; m=Q(10000); n=0
 while stack:
  a,b,c,d,t=stack.pop()
  p=lower(a,b,c,d)
  if p>E:
   m=min(m,p); n+=1; continue
  if t==32:
   return ('bad',float(p),tuple(float(x) for x in (a,b,c,d)),n)
  if b-a > d-c:
   x=(a+b)/2;stack.extend(((a,x,c,d,t+1),(x,b,c,d,t+1)))
  else:
   x=(c+d)/2;stack.extend(((a,b,c,x,t+1),(a,b,x,d,t+1)))
 return ('pass',n,float(m))

if __name__=='__main__':
 ranges=[("1.11","1.14",126),("1.14","1.145",148),("1.315","1.34",247),(".715",".718",217),(".845",".86",535)]
 for l,r,n in ranges:
  ans=verify(l,r)
  assert ans[0]=="pass" and ans[1]==n,ans
  print(l,r,ans)
