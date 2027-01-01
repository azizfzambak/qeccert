import numpy as np,re,glob
tk=np.load('tk3_10.npy');ids=np.flatnonzero(tk>1);cor=dict(zip(ids,np.load('corner_10.npy')));best=dict(zip(ids,np.load('best_10.npy')))
D={};tm=[]
for f in glob.glob('BB.*'):
    for l in open(f):
        a=l.split('|');D[int(l.split()[0])]=[float(x) for x in a[1].split()];cor[int(l.split()[0])]=max(cor[int(l.split()[0])],float(a[2].split()[1]));tm.append(sum(map(float,a[3].split())))
print(len(D),'branch time median/max',np.median(tm),max(tm))
G=lambda t:max(0,(t-1)/(t+1))
def ci(v):
    w=np.zeros(2000);w[:len(v)]=v;L=np.log(40);return w.mean()+np.sqrt(2*w.var(ddof=1)*L/2000)+7*L/3/1999
for n in range(8):
    v=[D[i][min(n,len(D[i])-1)] if i in D else 0.5 for i in ids];print('leaves',n+1,'open',sum(x>1 for x in v),f'mean {sum(map(G,v))/2000:.4%} upper {ci([G(x) for x in v]):.4%}')
c=[cor[i] for i in ids];print('corner',sum(x>1 for x in c),f'{sum(map(G,c))/2000:.4%}','violations',sum(cor[i]>D[i][-1]*(1+1e-9) for i in D))
v=np.array([min(D[i][-1],best[i]) if i in D else best[i] for i in ids]);print('all combined',(v>1).sum(),sum(map(G,v))/2000)
fail=np.load('fail.npy');print('failures',fail.sum(),'on open after pair',fail[[i for i in ids if best[i]>1]].sum(), 'on K3 open',fail[ids].sum())
print('K3 upper',ci([G(x) for x in tk[ids]]),'pair upper',ci([G(best[i]) for i in ids]))
b5=np.load('best_5.npy');print('5% pair upper',ci([G(x) for x in b5]))
t=[float(l.split()[-1])+float(l.split()[-2]) for f in glob.glob('[FB].*.10.*') for l in open(f)];print('signed 3 passes + corner, one direction: median s',np.median(t),max(t))
