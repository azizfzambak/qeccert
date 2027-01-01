"""Version 2 on hardware shots. usage: conf2.py VARIANT D ROUNDS   (rounds such as r70)"""
import sys; sys.path.insert(0,'/home/user/w/ref')
import subprocess
from concurrent.futures import ThreadPoolExecutor
from google_run import *; from refit import from_calibration
S={'main':'2 .625 0 9 100 1e-4 1e-3 2 500 1e-5 12','accurate':'2 .625 0 9 200 1e-5 1e-4 2 1000 1e-6 12'}
G=Path('/home/user/w/g/google_105Q_surface_code_d3_d5_d7'); v,D=sys.argv[1:3]; O=Path('/mnt/project-files/lean-decoder/runs2')/v; O.mkdir(parents=True,exist_ok=True)
C=Path('/home/user/w/c'); NS={('d7','r50'):20000,('d7','r90'):8000,('d5','r50'):10000,('d5','r90'):4000,('d7','r70'):20000,('d5','r70'):10000}
for pt in sorted(p.name for p in G.iterdir() if p.name[:2]==D):
  for b in 'XZ':
    for r in sys.argv[3:]:
        n=f'{pt}_{b}_{r}'; e=G/pt/b/r; N=NS[D,r]
        if (O/(n+'.npz')).exists(): continue
        x,act,pub,[(dem,_)]=load(e); m=C/(n+'.txt')
        if not m.exists(): m.write_text(model_text(from_calibration(e,dem)))
        P=[]
        for k,i in enumerate(np.array_split(np.arange(N),4)):
            f=C/f'{n}_{k}'; f.write_text(''.join(f"{q.sum()} {' '.join(map(str,np.flatnonzero(q)))}\n" for q in x[i].astype(np.uint8))); P.append(str(f))
        with ThreadPoolExecutor(4) as p: o=list(p.map(lambda f:subprocess.run(['/home/user/w/lean3',str(m),f,*S[v].split()],capture_output=True,text=True,check=True),P))
        z=np.concatenate([np.array(q.stdout.split(),float).reshape(-1,4) for q in o])
        np.savez(O/(n+'.npz'),pred=(z[:,1]>z[:,0]).astype(np.int8),actual=act[:N],z=z,**{'pub_'+k:v_[:N] for k,v_ in pub.items()})
        print(v,n,'no state',int((z[:,3]==2).sum()),o[0].stderr.strip()[:200],flush=True)
