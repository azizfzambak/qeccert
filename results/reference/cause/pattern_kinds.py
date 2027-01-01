import json,glob,collections
import numpy as np
C=collections.defaultdict(list); seen=collections.defaultdict(dict)
for f in sorted(glob.glob('pat/*.json')):
    n=f.split('/')[1][:9+0]; L=json.load(open(f)); exp=f.split('/')[1].split('_r10')[0]
    for s in '01':
        for d,o,size in L['4_'+s]:
            pts=[tuple(p)+(t,) for p,t in d]; c=collections.Counter(pts); pts=sorted(p for p,k in c.items() if k%2)
            par=len({p[0]%2 for p in pts})  # both check types?
            C[(len(pts),'both types' if par>1 else 'one type','one round' if len({p[2] for p in pts})==1 else 'two rounds')].append(size)
            seen[exp][tuple(pts)]=size
for k,v in sorted(C.items(),key=lambda k:-sum(k[1])): print(k,len(v),'sum of theta/2 per round x1e4: %.1f'%(1e4*sum(v)/16),'largest %.1f'%(1e4*max(v)))
for p in ('q4_7','q6_5','q6_9','q8_7'):
    a,b=seen[f'd5_at_{p}_X'],seen[f'd5_at_{p}_Z']; print(p,len(a),len(b),'in both',len(set(a)&set(b)))
top=sorted(((v,e,k) for e in seen for k,v in seen[e].items()),reverse=True)[:14]
for v,e,k in top: print(e,k,'%.1fe-4'%(1e4*v))
