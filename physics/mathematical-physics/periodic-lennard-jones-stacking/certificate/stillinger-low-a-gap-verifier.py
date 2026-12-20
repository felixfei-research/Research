
from fractions import Fraction as Q
from collections import Counter
K=5
A0,A1=Q(".718"),Q(".845")
L=Q(".600")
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

def force_lower(a,b,z,w,sh):
 def gd(q0,q1):
  return min(g(q0),g(q1))
 U=sum(mult*gd(a*a*i+z*z,b*b*i+w*w) for i,mult in sh.items())
 return 12*(w if U<0 else z)*U
R=Q(".49")
AREA=Q(".866")*A0*A0
Pup=879*G*A1*A1
Plo=878*Q("1.22474")*A0*A0
assert 4*Q(".866")**2<3 and 3*R*R>A1*A1
assert 2*Q("1.22474")**2<3<2*G**2
def plane_integral(s,z):
 return Q(22,7)/((s-1)*AREA)*(1+R/z+(R/z)**2)**s
def max_force_from(z):
 if z<4:
  p=Q(0); mesh=120
  for i in range(4):
   a=A0+(A1-A0)*i/4; b=A0+(A1-A0)*(i+1)/4
   for j in range(mesh):
    o=z+(4-z)*j/mesh; w=z+(4-z)*(j+1)/mesh
    p=max(p,*(force_upper(a,b,o,w,sh) for sh in S))
 else:p=Q(0)
 return max(p,12*plane_integral(4,max(z,Q(4)))*max(z,Q(4))**-5)
def max_bare_interval_force(z0,z1,a0=A0,a1=A1,mode="up"):
 side=Q(0); rs=[]
 for i in range(12):
  a=a0+(a1-a0)*i/12; b=a0+(a1-a0)*(i+1)/12
  for j in range(60):
   z=z0+(z1-z0)*j/60; w=z0+(z1-z0)*(j+1)/60
   if mode=="up":
    U=sum(mult*gup(a*a*i+z*z,b*b*i+w*w) for i,mult in S[1].items())+lateral_tail(a,4,K)
    rs.append(12*(z if U<0 else w)*U)
   else:
    rs.append(force_lower(a,b,z,w,S[1]))
 return max(rs) if mode=="up" else min(rs)
def rep_constant():
 T0=sum(mult*(A0*A0*i)**-4 for i,mult in S[0].items() if i>0)+lateral_tail(A0,4,K)
 return 12*L**-13-12*L**-7-12*L*T0
def v(q):return q**-6-2*q**-3
def ee(a,z,b,upper):
 x=a*a*b+z*z
 return v(x)
def vmax(l,u):return max(v(l),v(u))
def vmin(l,u):return v(l if l>=1 else (u if u<=1 else Q(1)))
if __name__=='__main__':
 caps=[Q(24),Q(24),Q(12),Q(4),Q(1)]
 for n,c in enumerate(caps):
  b=max_force_from(n*L); print("cut cap",n,float(b),float(c),flush=True);assert b<c
 C=12*plane_integral(4,5*L)
 force=sum((n+1)*c for n,c in enumerate(caps))+C*L**-5*Q(6,5)/(3*4**3)
 print("packing cutoff",float(Pup+36*force-rep_constant()),float(force),flush=True)
 assert Pup+36*force<rep_constant()
 # Phi_1(t) decreases up to .10, then jump to .30 is energetically decisive.
 eps=Q(".1"); dest=Q(".3")
 U=sum(mult*gup(A0*A0*b,A1*A1*b+eps**2) for b,mult in S[1].items())+lateral_tail(A0,4,K)
 assert U<0
 delta=[]
 for i in range(32):
  a=A0+(A1-A0)*i/32;b=A0+(A1-A0)*(i+1)/32
  e=sum(n*(vmax(a*a*q+dest**2,b*b*q+dest**2)-vmin(a*a*q+eps**2,b*b*q+eps**2)) for q,n in S[1].items()) + 2*lateral_tail(a,3,K)
  delta.append(e+dest*(Pup+9*force))
 print("short jump",float(max(delta)),flush=True)
 assert max(delta)<0
 fl=max_bare_interval_force(eps,Q(".5"))
 print("min .50",float(fl+Pup+9*force),flush=True)
 assert fl+Pup+9*force <0
 cs=[Q(24),Q(8),Q(3)]
 for m,c in enumerate(cs,2):
  b=max_force_from(Q(m,2));print("unblocked cap",m,float(b),float(c),flush=True);assert b<c
 Aforce=sum(m*c for m,c in enumerate(cs,2))+12*plane_integral(4,Q("2.5"))*Q(".5")**-5/(3*4**3)
 fl=max_bare_interval_force(Q(".5"),Q(".55"))
 print("min .55",float(fl+Pup+Aforce),flush=True);assert fl+Pup+Aforce<0
 fl=max_bare_interval_force(Q(".7"),Q(1),mode="lo")
 print("max .70",float(fl+Plo),flush=True);assert fl+Plo>0
