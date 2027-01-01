# exact check of the program: T (all corners), t_pair for the program's own order is not needed; T <= cert, corner <= T
import random,subprocess,itertools,sys
from fractions import Fraction as F
random.seed(5)
def Z(m,s,r,D):
    v={(0,0):F(1)}
    for (f,l,_),x in zip(m,r):
        n=dict(v)
        for (y,b),z in v.items(): n[(y^f,b^l)]=n.get((y^f,b^l),0)+z*x
        v=n
    return [v.get((s,0),F(0)),v.get((s,1),F(0))]
bad=0;n=0;R=[];worse=0
for it in range(120):
    D=random.randint(2,5);N=random.randint(6,11);k=random.choice([F(11,10),F(3,2)])
    m=[]
    for _ in range(N):
        fs=random.sample(range(D),random.randint(1,min(3,D)));p=F(random.randint(1,45),100)
        m.append((sum(1<<a for a in fs),int(random.random()<.35),p/(1-p)))
    C=[e for e in m if random.random()<.4];s=0
    for e in C:s^=e[0]
    z=Z(m,s,[e[2] for e in m],D)
    if not all(z):continue
    c=int(z[1]>z[0]);w=1-c
    hi=[e[2]*k for e in m];lo=[e[2]/k for e in m]
    zh=Z(m,s,hi,D);zl=Z(m,s,lo,D);T=0
    for b in itertools.product((0,1),repeat=N):
        q=Z(m,s,[h if x else l for x,h,l in zip(b,hi,lo)],D);T=max(T,q[w]/q[c])
    fl=float
    open('sm.model','w').write(f'{D} {N}\n'+' '.join(map(str,random.sample(range(D),D)))+'\n'+''.join(f"{e[1]} {fl(h/(1+h))!r} {bin(e[0]).count('1')} "+' '.join(str(a) for a in range(D) if e[0]>>a&1)+'\n' for e,h in zip(m,hi)))
    det=[a for a in range(D) if s>>a&1]
    open('sm.job','w').write(f"x {w} {fl(zl[c])*(1-1e-12)!r} {fl(zh[c])*(1+1e-12)!r} {fl(zh[w])*(1+1e-12)!r} {len(det)} "+' '.join(map(str,det))+'\n')
    for states in(100000,4):
        o=subprocess.run(['./signed','sm.model','sm.job','12','1',str(states),'1e-12','0',repr(fl(k)),'4'],capture_output=True,text=True).stdout.split()
        certs=[float(x.split()[1]) for x in ' '.join(o).split('|')[1:5]];low=float(o[o.index('corner')+1]);t3=float(zh[w]/zl[c])
        n+=1;bad+=min(certs)<fl(T)*(1-1e-9) or low>fl(T)*(1+1e-6)
        if (min(certs)<fl(T)*(1-1e-9) or low>fl(T)*(1+1e-6)) and states>9 : print(' '.join(o),'T',fl(T),'k',fl(k),'N',N);import shutil;shutil.copy('sm.model','bad.model');shutil.copy('sm.job','bad.job')
        if states>9: 
            worse+=min(certs)>t3*(1+1e-6)
            import math
            R.append((math.log(min(certs)/T),math.log(t3/T),math.log(T/low) if low else 9))
import statistics as S
print('runs',n,'violations',bad,'worse than K3',worse,'medians ln(cert/T) ln(K3/T) ln(T/corner)',[round(S.median(x),4) for x in zip(*R)])
