"""(1) Hardness for boundary-splittable models with two fired detectors: replace the edge e=(a,c) by boundary edges a->b1 (flips the
observable) and c->b0. (2) One fired detector: pruned Dijkstra decides 'holds on the box'. Both against enumeration of all faults."""
import random, heapq
r=random.Random(11)
def val(F,W,l,h): return sum(l[i] for i in F-W)-sum(h[i] for i in W-F)
def classes(nd,edges,T):
    """edges: (vertices that are detectors, flips). Boundary absorbs parity."""
    A,B=[],[]; m=len(edges); masks=[sum(1<<v for v in vs) for vs,_ in edges]; t=sum(1<<v for v in T)
    syn=[0]*(1<<m); cl=[0]*(1<<m)
    for f in range(1,1<<m):
        i=(f&-f).bit_length()-1; syn[f]=syn[f&(f-1)]^masks[i]; cl[f]=cl[f&(f-1)]^edges[i][1]
    for f in range(1<<m):
        if syn[f]==t: (B if cl[f] else A).append(frozenset(i for i in range(m) if f>>i&1))
    return A,B
def fails(A,B,l,h):      # some u in the box with a lightest fault outside (ties count)
    if not B: return False
    if not A: return True
    return any(all(val(F,W,l,h)<=0 for W in A) for F in B)
n1=[0,0]
while sum(n1)<700:       # part 1: undirected interval shortest path, positive weights
    n=r.randint(3,6); E=[(a,b) for a in range(n) for b in range(a+1,n) if r.random()<0.6]
    if not 2<=len(E)<=9: continue
    l=[r.randint(1,9) for _ in E]; h=[x+r.choice([0,2,5]) for x in l]; e=r.randrange(len(E)); a,c=E[e]
    J0,J1=[],[]
    for f in classes(n,[(x,0) for x in E],(0,n-1))[0]: (J1 if e in f else J0).append(f)
    want=fails(J0,J1,l,h)
    edges=[(x,0) for i,x in enumerate(E) if i!=e]+[((a,),1),((c,),0)]
    l2=[x for i,x in enumerate(l) if i!=e]+[l[e],0]; h2=[x for i,x in enumerate(h) if i!=e]+[h[e],0]
    A,B=classes(n,edges,(0,n-1)); got=fails(A,B,l2,h2)
    assert got==want; n1[want]+=1
print('two fired detectors: agree, [holds, fails] =',n1)
n2=[0,0]
while sum(n2)<3000:      # part 2
    n=r.randint(2,5); edges=[((a,b),0) for a in range(n) for b in range(a+1,n) if r.random()<0.6]
    for a in range(n):
        if r.random()<0.5: edges.append(((a,),0))
        if r.random()<0.5: edges.append(((a,),1))
    if not 2<=len(edges)<=11: continue
    l=[r.randint(0,9) for _ in edges]; h=[x+r.choice([0,1,3,6]) for x in l]; s=0
    A,B=classes(n,edges,(s,)); want=fails(A,B,l,h)
    ends=[vs if len(vs)==2 else (vs[0],n+o) for vs,o in edges]      # n: b0, n+1: b1, ordinary vertices of the graph
    def run(w,src,cap):
        d=[10**9]*(n+2); d[src]=0; pq=[(0,src)]
        while pq:
            x,v=heapq.heappop(pq)
            if x>d[v]: continue
            for i,vs in enumerate(ends):
                if v in vs:
                    y=vs[0]+vs[1]-v; z=x+w[i]
                    if z<d[y] and z<=cap[y]: d[y]=z; heapq.heappush(pq,(z,y))
        return d
    D=run(h,n,[10**9]*(n+2)); L=run(l,n+1,D); got=L[s]<10**9
    assert got==want,(edges,l,h); n2[want]+=1
print('one fired detector: agree, [holds, fails] =',n2)
