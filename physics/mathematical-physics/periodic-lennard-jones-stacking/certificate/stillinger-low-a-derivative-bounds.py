from stillinger_low_a_gap_verifier import *
def curvature(a,b,z,w,sh):
 # Enclose 12(q^-4−q^-7)−96 z²q^-5+168 z²q^-8.
 lo=hi=Q(0)
 for t,n in sh.items():
  q=a*a*t+z*z;r=b*b*t+w*w
  lo+= n*(12*(r**-4-q**-7)-96*w*w*q**-5+168*z*z*r**-8)
  hi+= n*(12*(q**-4-r**-7)-96*z*z*r**-5+168*w*w*q**-8)
 err=12*(lateral_tail(a,4,K)+lateral_tail(a,7,K))+w*w*(96*lateral_tail(a,5,K)+168*lateral_tail(a,8,K))
 return lo-err,hi+err
def curv_test(m,ma,mz):
 lo=Q(10**20);hi=-lo
 for i in range(ma):
  a=A0+(A1-A0)*i/ma;b=A0+(A1-A0)*(i+1)/ma
  for j in range(mz):
   z=m*(Q(".55")+Q(".15")*j/mz);w=m*(Q(".55")+Q(".15")*(j+1)/mz)
   for e in ((1,) if m==1 else (0,1)):
    l,r=curvature(a,b,z,w,S[e]);lo=min(lo,l);hi=max(hi,r)
 return lo,hi
def certified_anchors():
 cmin,_=curv_test(1,20,30);print("base nearest convexity",float(cmin),flush=True)
 assert cmin>Q(2000)
 caps=[Q(50),Q(15),Q(5),Q(2),Q(1)]
 for m,c in enumerate(caps,2):
  f=curv_test(m,12,24);v=max(abs(x) for x in f);print("cross Hessian",m,float(v),float(c),flush=True);assert v<c
 z=7*Q(".55");h=Q(".55")
 F2=sum(m*m*c for m,c in enumerate(caps,2)) + (
 84*plane_integral(4,z)*h**-6/(3*6**3) + 156*plane_integral(7,z)*h**-12/(9*6**9))
 print("cross Hessian sum",float(F2),flush=True);assert F2<Q(525)
 # Cheap distinct tilt derivative bound; use actual z-dependence in powers for all m>=2.
 # At z>=1.1, |q−3z²|<=2q and |G_e'|<=12z(20Q4+32Q7).
 z0=2*h; z1=6*h
 G2=Q(0)
 for m in range(2,7):
  z=m*h
  a=S[0];b=S[1]
  d=max(sum(n*(A0*A0*t+z*z)**-4 for t,n in sh.items()) for sh in S)+lateral_tail(A0,4,K)
  g=max(sum(n*(A0*A0*t+z*z)**-7 for t,n in sh.items()) for sh in S)+lateral_tail(A0,7,K)
  G2+= m*12*m*Q(".7")*(20*d+32*g)
 G2 += 12*(20*plane_integral(4,7*h)*h**-5/(3*6**3)+32*plane_integral(7,7*h)*h**-11/(9*6**9))
 total=G2+Q(".8")*F2
 print("tilted W derivative cross-row",float(total),flush=True);assert total<Q(2150)
 M=24;Z=(M+1)*h
 f=12*plane_integral(4,Z)*h**-5/(3*M**3)
 g=24*plane_integral(3,Z)*h**-4/(3*M**3)
 print("normal force tail, tilted tail",float(f),float(g+Q(".8")*f),flush=True)
 assert f<Q(".016") and g+Q(".8")*f<Q(".04")
 # Safe lateral remainders, all in fixed 10^(-12) units used by C++.
 for j,c in [(3,35073000),(4,60300),(5,200),(6,1),(7,1),(8,1)]:
  t=lateral_tail(A0,j,32); print("tail lateral",j,float(t),c,flush=True);assert t<Q(c,10**12)
if __name__=='__main__':certified_anchors()
