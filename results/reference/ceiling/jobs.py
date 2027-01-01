import numpy as np,sys,io,contextlib
sys.argv=['x','/root/w/g']
with contextlib.redirect_stdout(io.StringIO()): exec(open('/root/w/fin.py').read())
A1,_=P['1'];lo,hi=sys.argv[0],0
for tag,l,h in(('10','lo10','hi10'),('5','lo5','hi5')):
    L=P[l][0][r,d];Uc=P[h][1][r,d];Uw=P[h][1][r,1-d];t=Uw/L;np.save(f'tk3_{tag}.npy',t);print(tag,(t>1).sum(),np.where(t>1,(t-1)/(t+1),0).mean())
    for k,m in enumerate(M):
        sh=open(f'/root/w/g/{m}.shots').read().split('\n');ids=np.flatnonzero(t[1000*k:1000*k+1000]>1)
        for i in(0,1):
            open(f'J.{m}.{tag}.{i}','w').write(''.join(f'{1000*k+j} {1-d[1000*k+j]} {float(L[1000*k+j])!r} {float(Uc[1000*k+j])!r} {float(Uw[1000*k+j])!r} {sh[j]}\n' for j in ids[i::2]))
        q=open(f'/root/w/g/R.{m}.hi{tag}').read().split('\n');n=int(q[0].split()[0]);q[1]=' '.join(reversed(q[1].split()));open(f'R.{m}.hi{tag}','w').write('\n'.join(q))
np.save('R0.npy',A1[r,1-d]/A1[r,d]);np.save('fail.npy',fail)
