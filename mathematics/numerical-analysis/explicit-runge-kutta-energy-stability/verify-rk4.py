"""Replay the exact finite rational checks for the displayed ten-stage tableau."""
from fractions import Fraction as Q

T = [[0,0,0,0,0,0,0,0,0,0],[75,0,0,0,0,0,0,0,0,0],[-150,300,0,0,0,0,0,0,0,0],[-75,300,0,0,0,0,0,0,0,0],[-300,600,0,0,0,0,0,0,0,0],[1465,-1472,-634,-176,817,0,0,0,0,0],[-377,730,-148,-86,-44,0,0,0,0,0],[-203,-524,1490,-296,-317,0,0,0,0,0],[19,-494,-262,730,-368,150,300,150,0,0],[1273,76,-406,-1508,1465,-300,-300,-300,300,0]]
w = [1,4,2,4,1]*2
A = [[Q(x,300) for x in row] for row in T]
b = [Q(x,24) for x in w]
n = 10
one = [Q(1)]*n
dot = lambda u,v: sum(x*y for x,y in zip(u,v))
mv = lambda M,v: [dot(r,v) for r in M]
def determinant(M):
    M = [r[:] for r in M]
    det = Q(1)
    for i in range(len(M)):
        j = next((k for k in range(i,len(M)) if M[k][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            M[i], M[j] = M[j], M[i]
            det = -det
        d = M[i][i]
        det *= d
        for k in range(i+1,len(M)):
            q = M[k][i]/d
            for l in range(i+1,len(M)):
                M[k][l] -= q*M[i][l]
            M[k][i] = 0
    return det

c = mv(A,one)
assert c == [Q(i,4) for i in range(5)]*2
assert all(A[i][j]==0 for i in range(n) for j in range(i,n))
assert min(b)>0
Ac = mv(A,c)
assert Ac == [Q(0),Q(0),Q(1,4),Q(1,4),Q(1,2)]*2
M = [[b[i]*A[i][j]+b[j]*A[j][i]-b[i]*b[j] for j in range(n)] for i in range(n)]
assert mv(M,one)==mv(M,c)==[0]*n
assert determinant([r[:8] for r in M[:8]]) == Q(-184812097,597196800000000)
assert all(14400*M[i][j]==2*(w[i]*T[i][j]+w[j]*T[j][i])-25*w[i]*w[j] for j in range(n) for i in range(n))
X = [[1,x] for x in c[:5]]
Y = [[Q(3,5),Q(-4,5)],[Q(-4,5),Q(8,5)]]
Lc = [[sum(M[k][l] for k in (i,i+5) for l in (j,j+5)) for j in range(5)] for i in range(5)]
assert all(Lc[i][j]==(i==j)-dot(X[i],mv(Y,X[j])) for i in range(5) for j in range(5))
assert [[10*z for z in row] for row in Lc]==[[4,-4,-2,0,2],[-4,7,-2,-1,0],[-2,-2,8,-2,-2],[0,-1,-2,7,-4],[2,0,-2,-4,4]]
c2 = [x*x for x in c]
assert [dot(b,[x**k for x in c]) for k in range(5)]==[Q(1),Q(1,2),Q(1,3),Q(1,4),Q(77,384)]
assert dot(b,Ac)==Q(1,6) and dot(b,[x*y for x,y in zip(c,Ac)])==Q(1,8)
assert dot(b,mv(A,c2))==Q(1,12) and dot(b,mv(A,Ac))==Q(1,24)
assert max(sum(map(abs,row)) for row in A)<20
assert max(sum(map(abs,row)) for row in A[:5])<=3
assert max(sum(abs(x-y) for x,y in zip(A[i],A[i+5])) for i in range(5))<23
assert sum(abs(z) for row in M for z in row)==Q(2249,225)
assert 1+2*dot(b,[sum(map(abs,row)) for row in A])==Q(808,75)
assert Q(23,2048-23)<Q(1,88)
assert 11*(Q(2,88)+Q(1,88**2))<Q(1,2)
print("PASS: tableau, grouping, rank and kernels, all eight order conditions, fifth-order obstruction, and stability constants")
