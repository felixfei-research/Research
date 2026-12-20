#!/usr/bin/env python3
"""Finite range n=9..179, interval-checked lower stiffness inertia."""
import math, numpy as np

def outward_down(x): return np.nextafter(x, -np.inf)
def outward_up(x): return np.nextafter(x, np.inf)

class I:
    def __init__(self,l,h=None):
        self.l=np.asarray(l,dtype=np.float64)
        self.h=self.l if h is None else np.asarray(h,dtype=np.float64)
    def __add__(self,y):
        y=asI(y);return I(outward_down(self.l+y.l),outward_up(self.h+y.h))
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,y): return self + (-asI(y))
    def __rsub__(self,y): return asI(y) + (-self)
    def __mul__(self,y):
        y=asI(y); a=self.l*y.l;b=self.l*y.h;c=self.h*y.l;d=self.h*y.h
        return I(outward_down(np.minimum(np.minimum(a,b),np.minimum(c,d))),
                 outward_up(np.maximum(np.maximum(a,b),np.maximum(c,d))))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=asI(y); assert np.all(y.l*y.h>0)
        return self * I(outward_down(1/y.h),outward_up(1/y.l))
    def __rtruediv__(self,y): return asI(y)/self
    def __getitem__(self,j): return I(self.l[j],self.h[j])
    def sq(self):
        a=self.l*self.l;b=self.h*self.h
        return I(np.maximum(0.,outward_down(np.where((self.l<=0)&(self.h>=0),0.,np.minimum(a,b)))),
                 outward_up(np.maximum(a,b)))
    def mid(self): return .5*self.l+.5*self.h
    def abs_hi(self):return np.maximum(np.abs(self.l),np.abs(self.h))
def asI(x):return x if isinstance(x,I) else I(x)
def imax(x,y):
    x,y=asI(x),asI(y)
    return I(np.maximum(x.l,y.l),np.maximum(x.h,y.h))
def grow(n):
    return min(179, n if n<22 else n+n//10)
def band(n,N,Q=80):
    if n==N:
        b=np.arange(2,2*n-1,dtype=np.int64)
        return n,b,b
    js=np.array(sorted({(m*Q)//p for p in range(n,N+1) for m in range(2,2*p-1)}),dtype=np.int64)
    return Q,js,js+1
def stiff(n,N,Q,lo,hi,M):
    ll=I(lo)/Q;hh=I(hi)/Q
    KL=I(imax(imax(1-hh,ll-1),0.).l)*N
    KH=(1+ll)*N
    kl=I(np.maximum(0.,KL.l));kh=I(KH.l)
    origin1=kl-I(.25)/(kl+1);origin2=kh-I(.25)/(kh+1)
    last=(I(4)/5)*I(imax(2,n*ll).l)-I(7)/10
    assert np.all(last.l>0)
    Ri=np.arange(M//2,3*N*M+1,dtype=np.int64)
    Ra=I(Ri)/M
    R2=Ra.sq(); S2=R2/(N*N)
    X=imax(S2-1,0.)
    B=X.sq().sq()/(X.sq()*X+(I(10)/(n*n))*(1+X))
    if n==N and n in (9,10):
        dd,aa=(I(7)/20,5) if n==9 else (I(3)/10,7)
        U=imax(1+(S2-1)/dd,0.)
        G=dd*U.sq().sq()/(U.sq()*U+U.sq()+U+1+aa*S2)
        B=imax(B,G)
    B=I(np.maximum(0,(B*(N*N)).l))
    Rh=I(R2.h)
    Z=I(np.ones(len(Ri)-1))/(I(Ri[:-1])+I(Ri[1:]))
    Z2=Z.sq()
    d0=2*Z*(1+Z2/3+Z2.sq()/5+Z2.sq()*Z2/7+Z2.sq().sq()/9)
    rest=2*Z*Z2.sq().sq()*Z2/(11*(1-Z2))
    d=I(d0.l,(d0+rest).h)
    gam=I((9/I(d.h).sq()).l)
    assert np.all(gam.l>Rh.l[1:])
    cv=2*B[:-1]-Rh[1:]
    A=kl.sq()[None,:]+cv[:,None];C=kh.sq()[None,:]+cv[:,None];B0=B[:-1,None]
    Ga=gam[:,None]
    denom=(Ga+A)*(Ga+C)-B0.sq()
    assert np.all(denom.l>0)
    U=Ga*(A*(Ga+C)-B0.sq())/denom
    W=Ga*(C*(Ga+A)-B0.sq())/denom
    V=Ga.sq()*B0/denom
    L=d[:,None]; J=1/L
    da=(J+L*U/3,L*V/3,J+L*W/3)
    db=(-J+L*U/6,L*V/6,-J+L*W/6)
    def join(c,a,b):
        f=c[0]+a; middle=c[1:]+c[:-1];lastv=c[-1]+b
        return I(np.vstack((f.l,middle.l,lastv.l)),np.vstack((f.h,middle.h,lastv.h)))
    T=(join(da[0],origin1,last),join(da[1],0,0),join(da[2],origin2,last))
    return T,db

def verified_inertia(T,O,eta):
    aa,ab,ac=[x.mid() for x in T];oa,ob,oc=[x.mid() for x in O]
    n,N=aa.shape
    da,db,dc=[np.empty_like(aa) for i in range(3)]
    l1,l2,l3,l4=[np.empty_like(oa) for i in range(4)]
    da[0]=aa[0]-eta;db[0]=ab[0];dc[0]=ac[0]-eta
    for k in range(n-1):
        x=da[k];y=db[k];w=dc[k]
        dt=x*w-y*y
        if np.any(dt==0):return None
        l1[k]=(oa[k]*w-ob[k]*y)/dt
        l2[k]=(ob[k]*x-oa[k]*y)/dt
        l3[k]=(ob[k]*w-oc[k]*y)/dt
        l4[k]=(oc[k]*x-ob[k]*y)/dt
        da[k+1]=aa[k+1]-eta-(l1[k]*oa[k]+l2[k]*ob[k])
        db[k+1]=ab[k+1]-(l1[k]*ob[k]+l2[k]*oc[k])
        dc[k+1]=ac[k+1]-eta-(l3[k]*ob[k]+l4[k]*oc[k])
    if not all(np.all(np.isfinite(x)) for x in (da,db,dc,l1,l2,l3,l4)):return None
    A=I(da);B=I(db);C=I(dc)
    det=A*C-B.sq();t=A+C
    if np.any((det.l<=0)&(det.h>=0)) or np.any((det.l>0)&(t.l<=0)&(t.h>=0)):return None
    count=np.sum(det.h<0,axis=0)+2*np.sum((det.l>0)&(t.h<0),axis=0)
    L1,L2,L3,L4=map(I,(l1,l2,l3,l4))
    a=A[:-1];b=B[:-1];c=C[:-1]
    p11=L1*a+L2*b;p12=L1*b+L2*c
    p21=L3*a+L4*b;p22=L3*b+L4*c
    tri11=p11*L1+p12*L2
    tri12=p11*L3+p12*L4
    tri22=p21*L3+p22*L4
    def pad(x):
        z=np.zeros_like(x.l[0])
        return I(np.vstack((z,x.l)),np.vstack((z,x.h)))
    res11=T[0]-A-pad(tri11)
    res12=T[1]-B-pad(tri12)
    res22=T[2]-C-pad(tri22)
    off11=(O[0]-p11).abs_hi()
    off12=(O[1]-p12).abs_hi()
    off21=(O[1]-p21).abs_hi()
    off22=(O[2]-p22).abs_hi()
    res=res12.abs_hi()
    before1=np.vstack((np.zeros(N),outward_up(off11+off12)))
    before2=np.vstack((np.zeros(N),outward_up(off21+off22)))
    after1=np.vstack((outward_up(off11+off21),np.zeros(N)))
    after2=np.vstack((outward_up(off12+off22),np.zeros(N)))
    r1=outward_up(outward_up(before1+after1)+res)
    r2=outward_up(outward_up(before2+after2)+res)
    if np.any(res11.l<=r1) or np.any(res22.l<=r2):return None
    margin=min(np.min(outward_down(res11.l-r1)),np.min(outward_down(res22.l-r2)))
    return count,margin

def run(n,N,muQ=80,M=28):
    Q,lo,hi=band(n,N,muQ)
    out=[];mm=math.inf
    for j in range(0,len(lo),24):
        T,O=stiff(n,N,Q,lo[j:j+24],hi[j:j+24],M)
        ans=None
        for eta in [2.**(-19),2.**(-16),2.**(-13)]:
            ans=verified_inertia(T,O,eta)
            if ans is not None:break
        if ans is None:raise ArithmeticError(('unverified interval LDL residual',n,N,j))
        co,margin=ans;out.extend(map(int,co));mm=min(mm,margin)
    D=dict(zip(map(int,lo),out))
    Y=[(p,2*sum(D[(Q*m)//p] for m in range(2,2*p-1)),p*(p-1)) for p in range(n,N+1)]
    return Y,mm

if __name__=='__main__':
    import sys,time
    assert np.finfo(np.float64).nmant==52 and np.nextafter(1.,np.inf)>1.
    assert np.geterr()['over']!='ignore'
    n=int(sys.argv[1]) if len(sys.argv)>1 else 9
    end=int(sys.argv[2]) if len(sys.argv)>2 else 179
    st=time.monotonic()
    while n<=end:
        k=min(end,grow(n))
        out,e=run(n,k)
        worst=max(out,key=lambda t:t[1]/t[2])
        print('CERT', (n,k), "worst",worst,"diag_margin",float(e),"secs",round(time.monotonic()-st,3),flush=True)
        assert all(b<=cap for _,b,cap in out),out
        n=k+1
    print("FINITE_INERTIA_PASS")
