"""Check the reduction: possibly critical arc in an acyclic network with interval durations  <=>  failure of class 0 on a box
for the undirected graphlike model built from it (layering by subdivision, w' = M - w, flip edge = the arc)."""
import random, itertools
r=random.Random(3); agree=0; pos=0
def paths(adj,s,t):
    out=[]; st=[(s,[])]
    while st:
        v,p=st.pop()
        if v==t: out.append(p); continue
        for j,(a,b) in adj.get(v,[]): st.append((b,p+[j]))
    return out
for trial in range(1500):
    n=r.randint(3,6); arcs=[]
    for a in range(n):
        for b in range(a+1,n):
            if r.random()<0.5: arcs.append((a,b))
    if not arcs: continue
    lo=[r.randint(0,4) for _ in arcs]; hi=[x+r.randint(0,3) for x in lo]
    adj={}
    for j,(a,b) in enumerate(arcs): adj.setdefault(a,[]).append((j,(a,b)))
    P=paths(adj,0,n-1)
    if not P: continue
    e=r.randrange(len(arcs))
    # possibly critical: some path through e is longest at its best corner (h on it, l elsewhere)
    crit=any(e in p and all(sum(hi[j] if j in p else lo[j] for j in p) >= sum(hi[j] if j in p else lo[j] for j in q) for q in P) for p in P)
    # build the undirected model: layer by longest rank, subdivide
    rank=[0]*n
    for a in range(n):
        for (x,y) in arcs:
            if y==a: rank[a]=max(rank[a],rank[x]+1)
    edges=[]; L=[];H=[]; flip=None; nv=n; H0=max(hi)
    for j,(a,b) in enumerate(arcs):
        k=rank[b]-rank[a]; chain=[a]+[nv+i for i in range(k-1)]+[b]; nv+=k-1
        for i in range(k):
            edges.append((chain[i],chain[i+1]))
            if i==0: L.append(lo[j]); H.append(hi[j]); flip=len(edges)-1 if j==e else flip
            else: L.append(0); H.append(0)
    m=len(edges); M=(rank[n-1]+2)*H0+1; l=[M-x for x in H]; h=[M-x for x in L]
    # faults: edge sets with odd degree exactly at 0 and n-1 (enumerate; small)
    if m>16: continue
    A=[];B=[]
    for f in range(1<<m):
        deg=[0]*nv
        for i in range(m):
            if f>>i&1: deg[edges[i][0]]^=1; deg[edges[i][1]]^=1
        if all(deg[v]==(v in (0,n-1)) for v in range(nv)):
            F=[i for i in range(m) if f>>i&1]; (B if flip in F else A).append(F)
    if not A or not B:   # no path avoids / uses e
        holds = not B; 
    else:
        v=lambda F,W: sum(l[i] for i in F if i not in W)-sum(h[i] for i in W if i not in F)
        holds = min(max(v(F,W) for W in A) for F in B) > 0
    agree += holds == (not crit); pos+=crit
    assert holds == (not crit), (arcs,lo,hi,e)
print('cases',agree,'possibly critical',pos)
