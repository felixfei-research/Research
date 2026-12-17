from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from collections import defaultdict
@lru_cache(None)
def states(b):
 return [w for w in product([(0,0),(1,0),(0,1),(1,1),(2,0),(2,1)],repeat=4) if sum(p+c for p,c in w)<=b]
def test(N,A,tail=False):
 out=defaultdict(list)
 for d in (0,1):
  for r in range(4-2*d):
   for s in range(min(r,3-2*d-r)+1):
    for a in ([A] if tail else range(1,A)):
     mn=max(3*a+1,N);m=mn-a
     for H in range(max(0,a-r-s-d), (max(0,a-r-s-d)+1 if tail else (mn-a-r-s)//2+1)):
      K=max(H,mn-a-r-s-H)
      assert K>=H
      for which in range(-1,4 if d else 0):
       D=[1+int(j==which)for j in range(4)]
       bounds={}
       for i,(k,t) in enumerate(((K,s),(H,s),(K,r),(H,r))):
        for p in (0,1):
         q=t+D[i^1]-1
         z=k-D[i^2]
         g=0
         if tail:
          assert a>=20 and z>=a-5
          if q==0:g=F(1,2) if p else F(a-4,a+1)
         elif z>=0:
          g=max(0,F(k-q*a,a+1))
          if p:g=max(0,min(F((z*j)//a+1-q*j,j+1)for j in range(1,a+1)))
         f=g
         if z>=0 and k>0:
          if tail:
           if p:
            if q<=1:f=max(g,F(1,2))
           else:f=max(g,1)
          else:
           f=max(g,min(F(m*((z*j)//a+1)-2*q*j,m+2*j)for j in range(1,a+1)) if p else F(m*k-2*q*a,m+2*a))
         bounds[i,p]=g,f
       for w in states(5-r-s-2*d):
        P=[u for u,c in w]; C=[c for u,c in w]
        if any(p>=a for p in P):continue
        c=5-r-s-2*d-sum(P)-sum(C)
        if not tail and any(sum(P[2*i:2*i+2]+C[2*i:2*i+2])==0 and mn>=(a+1)*((s,r)[i]+D[2*i]+D[2*i+1])+(r,s)[i] for i in (0,1)):continue
        for j in range(16):
         if j.bit_count()>c:continue
         g=[1 if u else bounds[i,int(p>0)][1-int(bool(j>>i&1))] for i,(p,u) in enumerate(w)]
         if any(g[i]>=D[i] and not C[i] for i in range(4)):continue
         x=[s+g[0]+g[1],r+g[2]+g[3]]
         if any(x[u]*m>=18 and not (j>>(2*u)&3)for u in range(2)):continue
         def cost(a,b,l,q):
          if q==0:return (a+b)*l
          return a+b+(l-2)*min(a,b)*(q==1)
         val=cost(g[0],g[2],a,P[0]+P[2])+cost(g[1],g[3],a,P[1]+P[3])+cost(*x,m,c)
         if val>9:continue
         out[r,s,d].append((a,H,K,which,w,c,j,tuple(g),val))
 return out

small=test(23,20)
assert not test(23,20,True)
summary=set()
for (r,s,d),values in small.items():
 for a,H,K,which,w,c,j,g,cost in values:
  assert s==d==0 and r<=1 and w[0][1]==w[2][1]==1
  summary.add((a,H,r,c,w))
print('abstract survivors:')
for row in sorted(summary):print(row)
from itertools import product
def feasible(rows):
 def elim(rows):
  pos=[r for r in rows if r[-1]>0];neg=[r for r in rows if r[-1]<0]
  return set([r[:-1]for r in rows if r[-1]==0]+[tuple(p[-1]*v-n[-1]*u for u,v in zip(p,n))for p in pos for n in neg])
 return all(r[0]>=0 for r in elim(elim(rows)))
def tests(a,H,r,c,j,k,side,zz,ext,x,y):
 m=j+k+x+y
 h=H+r
 R=[(-a,-H)];L=[(0,1)]
 if ext==1:R.append((0,-1))
 if ext==2:R.append((-1,zz[-1]))
 ys=[j,m-k]if c==2 else [j,j+x,m-k]
 for i in range(c):
  (R if side[i] else L).append((ys[i],zz[i]))
 R.append((m,-h-1))
 if ext==3:L.append((m,r+1-h))
 if ext==4:L.append((m+1,zz[-1]))
 L.append((m+a,0))
 rows=[x,y,m+a-23]
 def dif(P,A,B):return (P[1]-A[1])*(B[0]-A[0])-(B[1]-A[1])*(P[0]-A[0])
 for chain,eps in [(R,1),(L,-1)]:
  for A,B in zip(chain,chain[1:]):
   rows.append(B[0]-A[0]-1)
   for P in chain:rows.append(-eps*dif(P,A,B))
 def compare(ref1,C1,ref2,C2,sgn,d):
  for p,(u,z) in zip(ref1,C1):
   p+=d[0]
   if p<ref2[0] or p>ref2[-1]:continue
   i=next(i for i in range(len(ref2)-1) if ref2[i]<=p<=ref2[i+1])
   rows.append(sgn*dif((u+d[1],z),C2[i],C2[i+1])-1)
 # dummy x=y=10 for fixed symbolic order
 M=j+k+20
 refR=[-a]+([0]if ext==1 else [-1]if ext==2 else [])+[u for i,u in enumerate([j,M-k]if c==2 else[j,j+10,M-k])if side[i]]+[M]
 refL=[0]+[u for i,u in enumerate([j,M-k]if c==2 else[j,j+10,M-k])if not side[i]]+([M]if ext==3 else [M+1]if ext==4 else [])+[M+a]
 for dx,dy in [(0,0),(M+a,m+a)]:
  compare(refR,R,refL,L,-1,(dx,dy))
  compare(refL,L,refR,R,1,(-dx,-dy))
 def area(C):return sum((b-a)*(s+t)for (a,s),(b,t) in zip(C,C[1:]))
 rows.append(9-2*(1 if c==2 and r==0 and ext==0 else a)-area(L)+area(R))
 return rows
def verify():
 count=0;bad=0
 for a,H,r,c in [(1,1,0,3),(1,1,0,2),(2,2,0,2),(1,0,1,2),(1,1,1,2),(2,1,1,2),(2,2,1,2)]:
  for ext in ([0] if r or c==3 else [0,1,3]if a==1 else [0,2,4]):
   for j in range(1,8):
    for k in range(1,9-j):
     for side in product([0,1],repeat=c):
      for zz in product(range(-H-r-1,2),repeat=c+int(ext in (2,4))):
       args=(a,H,r,c,j,k,side,zz,ext)
       X=tests(*args,0,0);Y=tests(*args,1,0);Z=tests(*args,0,1)
       rows=[(x,y-x,z-x)for x,y,z in zip(X,Y,Z)]
       if any(x<0 and y<=0 and z<=0 for x,y,z in rows):continue
       count+=1
       if feasible(rows):
        bad+=1
        if bad<10:print(args)
 print('checked',count,'unresolved',bad)
 assert bad==0
verify()