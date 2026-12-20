
from fractions import Fraction as R
from collections import Counter
B=R('14.316')
p=R(878)
cL=R('1.22474')
n=16
D=Counter(i*i+j*j+k*k for i in range(-n,n+1) for j in range(-n,n+1) for k in range(-n,n+1) if (i or j or k) and (i+j+k)%2==0)
Ar=sum(R(32*v,Q**6) for Q,v in D.items())+32*(R(24,9*n**9)+R(2,11*n**11))
Br=sum(R(4*v,Q**3) for Q,v in D.items())
astar=R('0.7721')
U=Ar*astar**-12-2*Br*astar**-6+879*astar**3
assert U<472
M=10**9
def root_interval(x,n):
    l=0;h=M
    target=x*M**n
    while h**n<=target:h*=2
    while h-l>1:
        m=(h+l)//2
        if m**n<=target:l=m
        else:h=m
    return R(l,M),R(h,M)
def C_lo(theta):
    return root_interval(13**13*theta*(p*cL/36)**12,13)[0]
al=R('0.65');au=R('1.37');th1=R(5,6);th2=R(11,20)
Acl,Acu=root_interval(al**24,13)
Aul,Auu=root_interval(au**24,13)
c1,c2=C_lo(th1),C_lo(th2)
left=3*th1*al**-12+c1*Acl-B/(1-th1)
left_dlog_upper=-36*th1*al**-12+R(24,13)*c1*Acu
right=c2*Aul-B/(1-th2)
print('pure FCC upper',float(U),'left lower',float(left),'log derivative upper',float(left_dlog_upper),'right lower',float(right))
assert left>472 and left_dlog_upper<0 and right>472
