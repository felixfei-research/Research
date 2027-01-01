#!/usr/bin/env python3
"""Generate and verify exact-int64 Gram certificates for selected stars. Floating arithmetic only proposes factor/order."""
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
import json,time,sys,hashlib,math,pathlib
from collections import defaultdict
from fractions import Fraction
z=json.load(open('robinson-corona-k2-candidate.json'))
n=int(sys.argv[1]) if len(sys.argv)>1 else 10
ids=list(map(int,sys.argv[2:])) or [0]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def ph(x):
 a,b,c,d=x;return (a+b-d,c+d,a+b,-a+c+d)
def tau(x):
 a,b,c,d=x;return (b-d,c+d-b,a+b-c,-a+c)
# Fast integer linear maps are verified on the four basis vectors.
from robinson_core import mul, PHI, TAU
for j in range(4):
 v=tuple(int(i==j) for i in range(4))
 assert ph(v)==mul(PHI,v) and tau(v)==mul(TAU,v)
def kids(t):
 kind,a,b,c=t;aa,bb,cc=ph(a),ph(b),ph(c)
 if kind==0:
  p=add(tau(a),c);return [(0,bb,cc,p),(1,p,bb,aa)]
 q=add(tau(b),a);r=add(tau(b),c);return [(1,r,cc,aa),(1,q,r,bb),(0,r,aa,q)]
def unpack(t):return (t[0],*(tuple(x) for x in t[1:]))
def inflate(ts,n):
 for _ in range(n):ts=[w for t in ts for w in kids(t)]
 return ts
def edges(t):
 a,b,c=t[1:];return [tuple(sorted(e)) for e in ((a,b),(b,c),(c,a))]
def build(idx,n):
 c,h=z['star_halos'][idx];core=inflate([unpack(t) for t in c],n);halo=inflate([unpack(t) for t in h],n)
 n0=len(core);nh=len(halo)
 seen={};rows=[];cols=[]
 # Store core edges and complete all their neighbors; halo-only edges irrelevant.
 for i,t in enumerate(core):
  for e in edges(t):
   if e in seen:
    j=seen[e];assert j>=0;rows.extend((i,j));cols.extend((j,i));seen[e]=-1
   else:seen[e]=i
 # A_OS arbitrary row IDs for distinct halo triangles; preserve multiple shared core edges.
 for k,t in enumerate(halo,start=n0):
  for e in edges(t):
   if e in seen:
    j=seen[e];assert j>=0;rows.append(k);cols.append(j);seen[e]=-1
 assert all(x==-1 for x in seen.values())
 AS=sparse.csr_matrix((np.ones(len(rows),dtype=np.int64),(rows,cols)),shape=(n0+nh,n0))
 assert np.all(np.asarray(AS.sum(axis=0)).ravel()==3)
 A=AS[:n0,:];assert (A-A.T).nnz==0
 # Exact numerator for B = (L−43/16)^2_{core} − 1/256 I.
 B=(256*(AS.T@AS)-160*A+24*sparse.eye(n0,format='csr',dtype=np.int64)).tocsr()
 assert B.dtype==np.int64 and (B-B.T).nnz==0
 # Embedding is a heuristic ORDER ONLY. No proof depends on the coordinates below.
 c3=np.asarray([add(add(t[1],t[2]),t[3]) for t in core],dtype=np.float64)
 roots=np.exp(1j*np.pi*np.arange(4)/5)
 pos=(c3@roots)/3
 xy=np.stack([pos.real,pos.imag],axis=-1)
 return B,xy,n0,nh
def nested(B,xy):
 order=[]
 def f(ids,A):
  m=len(ids)
  if m<=72:
   order.extend(ids.tolist());return
  coords=xy[ids];axis=int(np.argmax(np.ptp(coords,axis=0)))
  l=np.argpartition(coords[:,axis],m//2)[:m//2];left=np.zeros(m,dtype=np.bool_);left[l]=True
  src=np.repeat(np.arange(m),np.diff(A.indptr));dst=A.indices
  crossing=src[(left[src])&(~left[dst])];sep=np.zeros(m,dtype=np.bool_);sep[crossing]=True
  p=np.flatnonzero(left&~sep);q=np.flatnonzero(~left);r=np.flatnonzero(sep)
  if len(p)==0 or len(q)==0 or len(r)>=m*3//4:
   order.extend(ids.tolist());return
  f(ids[p],A[p,:][:,p].tocsr());f(ids[q],A[q,:][:,q].tocsr())
  order.extend(ids[r[np.argsort(coords[r,1-axis])]].tolist())
 f(np.arange(B.shape[0]),B)
 order=np.asarray(order,dtype=np.int64);assert len(order)==B.shape[0] and np.array_equal(np.sort(order),np.arange(B.shape[0]))
 return order
def shaarray(a):return hashlib.sha256(np.ascontiguousarray(a).view(np.uint8)).hexdigest()
for idx in ids:
 st=time.monotonic();B,xy,n0,nh=build(idx,n);print('built',idx,n,n0,nh,B.nnz,'seconds',time.monotonic()-st,flush=True)
 order=nested(B,xy);P=B[order,:][:,order].tocsr();F=(P/256.0).tocsc();st=time.monotonic()
 l=splu(F,permc_spec='NATURAL',diag_pivot_thresh=0,options={'SymmetricMode':True})
 assert np.array_equal(l.perm_c,np.arange(n0)) and np.array_equal(l.perm_r,np.arange(n0))
 L=l.L.tocsc();D=l.U.diagonal();print('proposed factor',idx,'min D',D.min(),'fill',L.nnz,'seconds',time.monotonic()-st,flush=True)
 if not np.all(np.isfinite(D)) or np.any(D<=0):print('PROPOSAL FAIL',idx);continue
 # Define an exact integer matrix M, regardless of factorization accuracy. Its Gram is PSD exactly.
 # L sqrt(D) is ONLY a way of proposing M; proof begins with M here.
 k=28
 w=L.data*np.sqrt(D)[np.repeat(np.arange(n0),np.diff(L.indptr))]
 scaled=np.rint(w*(2**k));assert np.all(np.isfinite(scaled)) and np.max(np.abs(scaled))<2**30
 M=sparse.csc_matrix((scaled.astype(np.int64),L.indices.copy(),L.indptr.copy()),shape=L.shape).tocsr()
 M.eliminate_zeros();assert M.has_canonical_format and M.dtype==np.int64
 # Exact integer row norms (Python arbitrary-precision, no wrap) bound every dot product and every partial sum by Cauchy.
 st=time.monotonic();maxsq=max(sum(int(x)**2 for x in M.data[M.indptr[i]:M.indptr[i+1]]) for i in range(n0));assert maxsq<2**61
 print('exact max row sum of squares',maxsq,'bound < 2^61 seconds',time.monotonic()-st,flush=True)
 # P is exact integer numerator. Scaling P by 2^(2k−8) exactly fits int64 by explicit bound.
 scale=1<<(2*k-8);assert int(np.max(np.abs(P.data)))*scale<2**61
 target=P*scale
 st=time.monotonic();prod=(M@M.T).tocsr();prod.sum_duplicates();prod.sort_indices();assert prod.dtype==np.int64 and prod.has_canonical_format
 # Each integer dot partial sum bounded by maxsq; each subtraction <2^62.
 R=(target-prod).tocsr();R.eliminate_zeros();assert R.dtype==np.int64
 absmax=int(np.max(np.abs(R.data))) if len(R.data) else 0
 maxnnz=int(np.max(np.diff(R.indptr)));assert absmax*maxnnz<2**62
 rmax=int(np.max(np.asarray(abs(R).sum(axis=1)).ravel()))
 frac=Fraction(rmax,1<<(2*k))
 print('EXACT Gram residual',idx,n,'rmax',rmax,'denom',1<<(2*k),'float',float(frac),'row nnz max',maxnnz,'max entry',absmax,'prod nnz',prod.nnz,'seconds',time.monotonic()-st,flush=True)
 success=frac<Fraction(1,100000)
 print('RIGOROUS LOCAL CERTIFICATE',idx,'PASS' if success else 'HOLD',flush=True)
 result={'star':idx,'level':n,'core':n0,'halo':nh,'energy':'43/16','localSubtracted':'1/256','quantizationExponent':k,'integerFactorNNZ':M.nnz,'permutationSHA256':shaarray(order),'factorDataSHA256':shaarray(M.data),'factorIndicesSHA256':shaarray(M.indices),'factorIndptrSHA256':shaarray(M.indptr),'exactNumeratorDataSHA256':shaarray(P.data),'exactGramNNZ':prod.nnz,'exactMaxFactorRowSquares':maxsq,'exactResidualRowNNZMax':maxnnz,'exactResidualAbsEntryMax':absmax,'exactResidualRowSumMax':rmax,'residualDenominator':1<<(2*k),'residualFraction':str(frac),'allowed':'1/100000','verifiedInt64NoOverflowTrue':True,'PASS':success}
 raw=(json.dumps(result,indent=2)+'\n').encode();pathlib.Path(f'robinson-exact-local-{n}-{idx}.json').write_bytes(raw)
 # Save exact proposed integer factor and verified permutation for independent cold checking; source can regen matrices.
 sparse.save_npz(f'robinson-integer-factor-{n}-{idx}.npz',M,compressed=True)
 np.save(f'robinson-order-{n}-{idx}.npy',order,allow_pickle=False)
 print('receipt SHA',hashlib.sha256(raw).hexdigest(),flush=True)

