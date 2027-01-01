#!/usr/bin/env python3
"""Exact verifier for frozen Robinson integer Gram certificates.
No eigensolver, floating-point multiplication, or numerical error model is used.
The geometric source uses cyclotomic integer arithmetic. Numerical factor
construction is a separate, nontrusted step.
"""
import sys,json,time,pathlib,hashlib
import numpy as np
from scipy import sparse
from fractions import Fraction
from collections import defaultdict
ROOT=pathlib.Path(__file__).resolve().parent
from robinson_core import kids
data=json.loads((ROOT/'robinson-corona-k2-candidate.json').read_bytes())
def unpack(t):return (t[0],*(tuple(x) for x in t[1:]))
def inflate(tiles,n):
 for _ in range(n):tiles=[item for t in tiles for item in kids(t)]
 return tiles
def edges(t):
 _,a,b,c=t;return (tuple(sorted((a,b))),tuple(sorted((b,c))),tuple(sorted((c,a))))
def exact_B(index,n):
 base_core,base_halo=data['star_halos'][index]
 core=inflate([unpack(t) for t in base_core],n);halo=inflate([unpack(t) for t in base_halo],n)
 n0=len(core);alltiles=core+halo
 assert len(set(alltiles))==len(alltiles)
 incident=defaultdict(list)
 for i,t in enumerate(alltiles):
  for e in edges(t):incident[e].append(i)
 neighbors=[[] for _ in core]
 for pair in incident.values():
  assert len(pair)<=2
  if len(pair)==2:
   i,j=pair
   if i<n0:neighbors[i].append(j)
   if j<n0:neighbors[j].append(i)
 assert all(len(row)==3 and len(set(row))==3 for row in neighbors)
 row=np.asarray([j for neighbors_i in neighbors for j in neighbors_i],dtype=np.int64)
 col=np.repeat(np.arange(n0,dtype=np.int64),3)
 AS=sparse.csr_matrix((np.ones(3*n0,dtype=np.int64),(row,col)),shape=(len(alltiles),n0))
 A=AS[:n0,:]
 assert AS.dtype==np.int64 and np.all(AS.data==1) and (A-A.T).nnz==0
 # Exact unit adjacency; each entry of AS.T@AS is an integer <=3.
 B=(256*(AS.T@AS)-160*A+24*sparse.eye(n0,dtype=np.int64,format='csr')).tocsr()
 B.sum_duplicates();B.sort_indices()
 assert B.dtype==np.int64 and (B-B.T).nnz==0
 return B,len(halo)
def verify(i,n=10,k=28):
 st=time.monotonic();B,halo=exact_B(i,n);N=B.shape[0]
 M=sparse.load_npz(ROOT/f'robinson-integer-factor-{n}-{i}.npz').tocsr()
 order=np.load(ROOT/f'robinson-order-{n}-{i}.npy',allow_pickle=False)
 assert M.shape==(N,N) and M.dtype==np.int64 and M.has_canonical_format
 assert order.dtype==np.int64 and order.shape==(N,) and np.array_equal(np.sort(order),np.arange(N))
 # Independent sparse product: exact within signed 64-bit range for every summand and all partial sums.
 maxsq=max(sum(int(v)*int(v) for v in M.data[M.indptr[j]:M.indptr[j+1]]) for j in range(N))
 assert maxsq<2**61
 scale=1<<(2*k-8);assert int(np.max(np.abs(B.data)))*scale<2**61
 target=(B[order,:][:,order]*scale).tocsr()
 product=(M@M.T).tocsr();product.sum_duplicates();product.sort_indices()
 assert product.dtype==np.int64
 R=(target-product).tocsr();R.sum_duplicates();R.sort_indices();R.eliminate_zeros()
 assert R.dtype==np.int64 and R.has_canonical_format
 absmax=int(np.max(np.abs(R.data))) if R.nnz else 0
 maxnz=int(np.max(np.diff(R.indptr)))
 assert absmax*maxnz<2**62
 # Absolute row sums, all nonnegative, have exact integer partial sums < 2^62.
 rmax=int(np.max(np.asarray(abs(R).sum(axis=1)).ravel()))
 assert Fraction(rmax,1<<(2*k))<Fraction(1,100000)
 out={'star':i,'n':n,'N':N,'halo':halo,'factorNNZ':M.nnz,'maxExactRowSquaredNorm':maxsq,'residualNumerator':rmax,'residualDenominator':1<<(2*k),'rationalResidual':str(Fraction(rmax,1<<(2*k))),'exactSignedInt64NoOverflow':True,'PASS':True,'elapsed':time.monotonic()-st}
 print(json.dumps(out,sort_keys=True),flush=True)
 return out
if __name__=='__main__':
 ids=list(map(int,sys.argv[1:])) or list(range(9))
 rows=[verify(i) for i in ids]
 out={'verifiedStarClasses':ids,'allRequestedPASS':True,'rows':rows}
 (ROOT/('robinson-replay-'+('-'.join(map(str,ids)))+'.json')).write_text(json.dumps(out,indent=2)+'\n')

