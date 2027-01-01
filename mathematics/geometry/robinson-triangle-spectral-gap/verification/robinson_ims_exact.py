#!/usr/bin/env python3
"""Exact finite geometric row bound for graph Laplacian squared at E=43/16."""
from fractions import Fraction as F
from collections import defaultdict
import json,hashlib
from robinson_core import add, sub, mul, conj
def unpack(t):return (t[0],*(tuple(x) for x in t[1:]))
def edges(t):
 a,b,c=t[1:];return [tuple(sorted(pair)) for pair in ((a,b),(b,c),(c,a))]
def center3(t):return add(add(t[1],t[2]),t[3])
def dist2(a,b):
 v=sub(center3(a),center3(b));z=mul(v,conj(v));assert z[1]==0 and z[3]==-z[2]
 return (F(z[0]-z[2],9),F(z[2],9))
def upper(a,b):return a+b*(F(1619,1000) if b>=0 else F(1618,1000))
# phi in (1.618,1.619), since polynomial increasing there.
p=lambda x:x*x-x-1
assert p(F(1618,1000))<0<p(F(1619,1000))
z=json.load(open('robinson-corona-k2-candidate.json'));allrows=[]
for center,tiles in z['complete_coronas']:
 c=unpack(center);ts=[unpack(t) for t in tiles];eid=defaultdict(list);adj=defaultdict(set)
 for t in ts:
  for e in edges(t):eid[e].append(t)
 for e,l in eid.items():
  assert len(l)<=2
  if len(l)==2:adj[l[0]].add(l[1]);adj[l[1]].add(l[0])
 assert len(adj[c])==3 and all(len(adj[k])==3 for k in adj[c])
 twohop=defaultdict(int)
 for v in adj[c]:
  for w in adj[v]:twohop[w]+=1
 D=tuple(sum((dist2(c,w)[i]*abs(F(twohop.get(w,0))-F(5,8)*(w in adj[c])) for w in (set(twohop)|adj[c])-{c}),F(0)) for i in (0,1))
 assert upper(*D)<7
 allrows.append({'a':str(D[0]),'b':str(D[1]),'upper':str(upper(*D))})
maxrow=max(F(x['upper']) for x in allrows)
# Lipschitz-square bound normalized barycentric vector <=16/s².
# acute b=1/phi, h²=1-b²/4; obtuse b=phi, h²=1-b²/4.
phi_lo=F(1618,1000);phi_hi=F(1619,1000)
intervals=[(1/phi_hi,1/phi_lo),(phi_lo,phi_hi)]
for blo,bhi in intervals:
 assert 3*(2/blo**2)<16
 assert 3*(F(3,2)/(1-bhi**2/4))<16
# phi^20=F20*phi+F19
assert 6765*phi_lo+4181>15120
error=F(56,15120);threshold=F(1,256);res_allow=F(1,100000);radius=F(1,100)
assert threshold-error-res_allow>radius**2
out={'energy':'43/16','rows':len(allrows),'max_rational_row_bound':str(maxrow),'proved_row_bound':'7','normalized_hat_Lipschitz_square_bound':'16 / phi^(2n)','n':10,'IMS_error_upper':str(error),'local_target':str(threshold),'residual_allow':str(res_allow),'target_gap_radius':str(radius),'strict_margin':str(threshold-error-res_allow-radius**2),'local_matrices_not_certified_here':True,'rows_exact_field':allrows}
raw=json.dumps(out,indent=2).encode()+b'\n';open('robinson-ims-exact.json','wb').write(raw)
print(out['rows'],maxrow,'IMS',error,'margin after final target',out['strict_margin'],hashlib.sha256(raw).hexdigest())

