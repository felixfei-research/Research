
from fractions import Fraction as Q
from collections import Counter
K=5
A0,A1=Q("1.145"),Q("1.315")
L=Q(".645")
G=Q("1.22475")
def shells(K,e):
 shift=Q(e,3)
 v=[(Q(i)+shift,Q(j)+shift) for i in range(-K,K+1) for j in range(-K,K+1)]
 return Counter(i*i+i*j+j*j for i,j in v)
S=[shells(K,e) for e in (0,1)]
def lateral_tail(a,s,K):
 return 8*(Q(4,3)/(a*a))**s*(1-Q(1,3*(K+1)))**(-2*s)*Q(1,(2*s-2)*K**(2*s-2))
def g(q):return q**-4-q**-7
gmax=Q(".204")
assert (gmax*Q(7,3))**3 > Q(4,7)**4
def gup(q0,q1):
 if q1**3<=Q(7,4):return g(q1)
 if q0**3>=Q(7,4):return g(q0)
 return gmax
def force_upper(a,b,z,w,sh):
 U=sum(mult*gup(a*a*i+z*z,b*b*i+w*w) for i,mult in sh.items())+lateral_tail(a,4,K)
 return max(Q(0),12*w*U)
def certify(a0,a1,L):
 # split into exact small a,z cells; use coarser a and z if sufficient
 caps=[Q(8),Q(8),Q(3),Q(1,2),Q(1,8)]
 for n in range(5):
  cap=caps[n];zz=n*L
  # 3.3 exceeds 5L; mode n=0 also all z through this region
  high=Q("3.3")
  mesh=120
  mza=Q(0)
  for i in range(3):
   a=a0+(a1-a0)*i/3; b=a0+(a1-a0)*(i+1)/3
   for j in range(mesh):
    z=zz+(high-zz)*j/mesh; w=zz+(high-zz)*(j+1)/mesh
    mza=max(mza,*(force_upper(a,b,z,w,sh) for sh in S))
  print(n,float(mza),float(cap),flush=True)
  assert mza<cap
 C=12*Q(22,7)/(3*Q(".866")*a0*a0)*(1+Q(".76")/(5*L)+(Q(".76")/(5*L))**2)**4
 assert  (Q(".76")/a1)**2 > Q(1,3) and 4*Q(".866")**2<3
 assert all(C*(Q("3.3"))**-5<c for c in caps)
 Pforce=sum((n+1)*c for n,c in enumerate(caps)) + C*L**-5*Q(6,5)/Q(3*4**3)
 force=879*G*a1*a1
 assert 2*G*G>3
 T0=sum(mult*(a0*a0*i)**-4 for i,mult in S[0].items() if i>0)+lateral_tail(a0,4,K)
 rep=12*L**-13-12*L**-7-12*L*T0
 print('pressure, force factor, rep, M4-6 cut',float(force),float(Pforce),float(rep),float(force+36*Pforce-rep),flush=True)
 assert force+36*Pforce<rep
 assert force+9*Pforce<rep
 return Pforce
if __name__=='__main__':
 certify(A0,A1,L)

def negative_tail_after_m4(a):
 N=12
 K=8
 Ss=[shells(K,e) for e in (0,1)]
 T=lateral_tail(a,3,K)
 def Q3(t,X):
  return sum(cnt*(a*a*i+t*t)**-3 for i,cnt in X.items())
 # at m=5, z≥L; each of the shortest-lateral bonds is at least -1
 m5=max(m+2*Q3(L,{i:cnt for i,cnt in X.items() if i!=min(X)}) for X,m in zip(Ss,[1,3]))+2*T
 m6andup=6*sum(max(Q3(n*L,X) for X in Ss)+T for n in range(2,N))
 C=Q(22,7)/(2*Q(".866")*a*a)*(1+Q(".76")/(N*L)+(Q(".76")/(N*L))**2)**3
 m6andup+=6*C*L**-4/(3*(N-1)**3)
 return m5,m6andup
if __name__=='__main__':
 for a in ("1.145","1.205"):
  x,y=negative_tail_after_m4(Q(a)); print("tail",a,float(x),float(y),float(x+y))

  assert x+y<Q("8.070" if a=="1.145" else "7.476")
 assert 9*lateral_tail(A0,3,7)<Q(".011")
