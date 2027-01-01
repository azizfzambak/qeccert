import numpy as np,re,glob,sys
tag=sys.argv[1];tk=np.load(f'tk3_{tag}.npy');R0=np.load('R0.npy')
def rd(p):
    o={}
    for f in glob.glob(f'{p}.*.{tag}.*'):
        for l in open(f):
            m=re.search(r'best (\S+) corner (\S+)',l);o[int(l.split()[0])]=(float(m[1]),float(m[2]))
    return o
D={p:rd(p) for p in sys.argv[2:]};ids=np.flatnonzero(tk>1)
g=lambda t:np.maximum(0,(t-1)/(t+1))
def rep(n,t):print(f'{n:14s} uncertified {int((t>1).sum()):4d}  mean {g(t).sum()/2000:.4%}  median ln(t/R0) {np.median(np.log(t/R0[ids])):.3f}')
rep('K3',tk[ids]);b=tk[ids];c=R0[ids]*0
for p,o in D.items():
    print(p,len(o));t=np.array([o[i][0] if i in o else tk[i] for i in ids]);t=np.where(np.isfinite(t),t,1e9);rep(p,t);b=np.minimum(b,t);c=np.maximum(c,[o[i][1] if i in o else 0 for i in ids])
rep('best of all',b);rep('corner (low)',np.maximum(c,1e-9));rep('R0',R0[ids]);print('cert<corner',(b<c*(1-1e-9)).sum())
np.save(f'best_{tag}.npy',b);np.save(f'corner_{tag}.npy',c)
