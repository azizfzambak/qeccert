"""Ceilings and the refutation test at d=5 from the certified_beam passes. python fin.py [FOLDER]; 'todo' as 2nd argument writes the second-stage jobs."""
import os,sys,numpy as np
from scipy.stats import beta
D=sys.argv[1]+'/';M=('d5X','d5Z');r=np.arange(2000)
def load(n):
    A=np.full((2000,2),0.);B=np.full((2000,2),np.inf)   # lower and upper bounds of Z_0, Z_1
    for k,m in enumerate(M):
        for i in range(4):
            for l in open(f'{D}O.{m}.{n}.{i}'):
                t=l.split();j=1000*k+int(t[0])*4+i;z=np.array(t[1:3],float);c=np.array(t[3:5],float);A[j]=z*(1-1e-9);B[j]=z+c
        f=f'{D}O2.{m}.{n}'
        for i in range(4):
            if os.path.exists(f'{f}.{i}'):
                ids=[int(x) for x in open(f'{D}T.{m}.{n}.id{i}')]
                for l in open(f'{f}.{i}'):
                    t=l.split();j=1000*k+ids[int(t[0])];z=np.array(t[1:3],float);c=np.array(t[3:5],float)
                    A[j]=np.maximum(A[j],z*(1-1e-9));B[j]=np.minimum(B[j],z+c)
    assert np.isfinite(B).all(); assert (A<=B).all()
    return A,B
P={n:load(n) for n in('1','lo5','hi5','lo10','hi10')}
act=np.concatenate([np.load(f'/mnt/project-files/decoder-switch-trial/google/d5_at_q4_7_{m[2]}_r10.npz')['actual'][np.load(D+m+'.idx.npy')] for m in M])
A,B=P['1'];d=(A[:,1]>A[:,0]).astype(int);fail=d!=act;e=A[r,1-d]/A.sum(1)
def tail(q,k):
    F=np.zeros(len(q)+1);F[0]=1
    for x in q:F[1:]=F[1:]*(1-x)+F[:-1]*x;F[0]*=1-x
    return F[k:].sum()
todo={}
for c,lo,hi in((1,'1','1'),(1.05,'lo5','hi5'),(1.1,'lo10','hi10')):
    low=P[lo][0][r,d];up=P[hi][1][r,1-d];kept=P[hi][0][r,1-d]
    t=np.where(low>0,up/np.maximum(low,1e-300),np.inf);t0=np.where(low>0,kept/np.maximum(low,1e-300),np.inf)
    q=np.where(np.isinf(t),1,t/(1+np.where(np.isinf(t),0,t)));q0=np.where(np.isinf(t0),1,t0/(1+np.where(np.isinf(t0),0,t0)))
    x=(t>1)|((q-q0>1e-4)&(q>1.05*q0))
    for n in{lo,hi}:todo[n]=x
    u=int((t>1).sum());w=np.where(t>1,np.clip(2*q-1,0,1),0);n=2000;k=t<=1
    print(f'c={c} loose or open {x.sum()} | uncertified {u}, P(U) {u/n:.4%} upper {beta.ppf(.95,u+1,n-u):.4%} | ceiling2 {w.mean():.4%} upper {w.mean()+np.sqrt(2*w.var(ddof=1)*np.log(40)/n)+7*np.log(40)/3/(n-1):.4%} | failures {fail.sum()} = {fail.mean():.3%}')
    print('   t of the open shots',np.sort(t[t>1])[:12].round(2))
    for name,s in(('certified',k),('all',k|True),*((f'cert {m}',k&(r//1000==i)) for i,m in enumerate(M)),('cert q<=.05',k&(q<=.05)),('cert q>.05',k&(q>.05))):
        print(f'   5c {name}: shots {s.sum()} failures {fail[s].sum()} largest expected {q[s].sum():.2f} p {tail(q[s],fail[s].sum()):.4f} | kept-mass estimate at c=1 {e[s].sum():.2f}')
if 'todo' in sys.argv:
    for n,x in todo.items():
        for k,m in enumerate(M):
            sh=open(D+m+'.shots').read().split('\n');ids=np.flatnonzero(x[1000*k:1000*k+1000])
            for i in range(4):
                open(f'{D}T.{m}.{n}.id{i}','w').write(''.join(f'{j}\n' for j in ids[i::4]));open(f'{D}T.{m}.{n}.s{i}','w').write(''.join(sh[j]+'\n' for j in ids[i::4]))
if 'gap' in sys.argv:
    for c,lo,hi in((1,'1','1'),(1.05,'lo5','hi5'),(1.1,'lo10','hi10')):
        low=P[lo][0][r,d];up=P[hi][1][r,1-d];k=P[hi][0][r,1-d];q=up/(up+low);q0=k/(k+low);g=q-q0
        w0=np.where(k>low,2*q0-1,0);print(c,'slack sum',g.sum(),'best possible with this test: open',(k>low).sum(),'ceiling2',w0.mean())
        for th in(1e-3,3e-3,5e-3,1e-2):print('  slack>',th,(g>th).sum(),'left out',g[g<=th].sum())
if 'todo2' in sys.argv:
    for c,lo,hi in((1,'1','1'),(1.05,'lo5','hi5'),(1.1,'lo10','hi10')):
        low=P[lo][0][r,d];up=P[hi][1][r,1-d];k=P[hi][0][r,1-d];x=up/(up+low)-k/(k+low)>1e-3
        for j,m in enumerate(M):
            sh=open(D+m+'.shots').read().split('\n');ids=np.flatnonzero(x[1000*j:1000*j+1000])
            for i in range(4):
                open(f'{D}T.{m}.{hi}.id{i}','w').write(''.join(f'{a}\n' for a in ids[i::4]));open(f'{D}T.{m}.{hi}.s{i}','w').write(''.join(sh[a]+'\n' for a in ids[i::4]))
