#!/usr/bin/env python3
"""Exact closure of finite vertex-neighbor coronas for the Robinson substitution."""
from robinson_core import *
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 2
seed=[(k,Z,ONE,P[1 if k==0 else 3]) for k in (0,1)]
q=deque((x,(x,)) for x in seed);seen=set(q);maxsize=0;steps=0
complete=[]
def full(center,ts):
    # Angle sum at each center vertex must be 360 (=10 angle units of 36°).
    counts={x:0 for x in center[1:]}
    for k,a,b,c in ts:
        for x,z in [(a,1 if k==0 else 3),(b,2 if k==0 else 1),(c,2 if k==0 else 1)]:
            if x in counts:counts[x]+=z
    assert all(v<=10 for v in counts.values()),counts
    return all(v==10 for v in counts.values())
def cluster(center,by,K):
    layer={center};allset={center}
    for _ in range(K):
        new=set().union(*(by[x] for c in layer for x in c[1:]))-allset
        allset|=new;layer=new
    return allset
def isfull(center,ts,K):
    # Full K-corona iff all vertices of every tile at radii <=K-1 have complete angle sum.
    by=defaultdict(set)
    for t in ts:
        for x in t[1:]:by[x].add(t)
    interior=cluster(center,by,K-1)
    verts=set(x for t in interior for x in t[1:])
    counts={x:0 for x in verts}
    for k,a,b,c in ts:
        for x,z in [(a,1 if k==0 else 3),(b,2 if k==0 else 1),(c,2 if k==0 else 1)]:
            if x in counts:counts[x]+=z
    assert all(v<=10 for v in counts.values()),counts
    return all(v==10 for v in counts.values())
def edges(t):
    _,a,b,c=t;return [tuple(sorted(x)) for x in ((a,b),(b,c),(c,a))]
def iscollinear(x,y,z):
    c=mul(sub(y,x),conj(sub(z,x)));return c==conj(c)
def boundary_subsegments(parent,e):
    x,y=[mul(PHI,v) for v in e]
    ans=set()
    for kid in kids(parent):
        for a,b in edges(kid):
            if iscollinear(x,y,a) and iscollinear(x,y,b):ans.add(tuple(sorted((a,b))))
    return ans
pairs=set()
while q:
    center,ts=q.popleft();steps+=1
    checktiles(ts);ed=graphcheck(ts);maxsize=max(maxsize,len(ts))
    if isfull(center,ts,K):complete.append((center,ts))
    for edge,prev in ed.items():
        if len(prev)==2:
            key=tuple(sorted(prev))
            if key not in pairs:
                assert boundary_subsegments(prev[0],edge)==boundary_subsegments(prev[1],edge)
                pairs.add(key)
    cs=kids(center)
    tt=list(it for t in ts for it in kids(t));assert len(tt)==len(set(tt))
    by=defaultdict(set)
    for t in tt:
        for x in t[1:]:by[x].add(t)
    for c in cs:
        patch=cluster(c,by,K);key=normalize(c,patch)
        if key not in seen:seen.add(key);q.append(key)
    if steps%500==0:print("STEP",steps,len(seen),len(q),maxsize,len(complete),flush=True)
    if steps>50000:raise RuntimeError('cap')
print("DONE",K,len(seen), "complete",len(complete),"maxsize",maxsize, "complete sizes", Counter(len(t) for c,t in complete), "edge-pair matches",len(pairs))
assert all(all(len(graphcheck(t)[tuple(sorted((x,y)))])==2 for x,y in zip(c[1:],c[2:]+c[1:2])) for c,t in complete)
out={'prototypes':len(seed),'radius':K,'closed_types':len(seen),'complete_types':len(complete),'max_tiles':maxsize,'exact_boundary_matches':len(pairs),'complete_coronas':sorted(complete)}
def star_key(v,core,halo):
    def norm(t,j,mirror):
        f=lambda x:mul(P[j],sub(x,v))
        g=(lambda x:conj(f(x))) if mirror else f
        return tuple([t[0]]+[g(x) for x in t[1:]])
    return min((tuple(sorted(norm(t,j,m) for t in core)),tuple(sorted(norm(t,j,m) for t in halo))) for j in range(10) for m in (0,1))
keys=set()
for c,ts in complete:
    for v in c[1:]:
        core={t for t in ts if v in t[1:]}
        G=graphcheck(ts)
        halo={t for s in core for e in edges(s) for t in G[e]}-core
        keys.add(star_key(v,core,halo))
print("STAR HALOS",len(keys),"core counts",Counter(len(c) for c,h in keys),"halo counts",Counter(len(h) for c,h in keys))
out['star_halos']=sorted(keys)
encoded=json.dumps(out,separators=(',',':')).encode()
open(f'robinson-corona-k{K}-candidate.json','wb').write(encoded)
print('certificate',len(encoded),hashlib.sha256(encoded).hexdigest())

