import numpy as np,re,glob
g={}
for p in'FB':
    for f in glob.glob(f'{p}.*.10.*'):
        for l in open(f):g[p,int(l.split()[0])]=float(re.search(r'best (\S+)',l)[1])
tk=np.load('tk3_10.npy');n={'F':0,'B':0};out={}
for m in('d5X','d5Z'):
    for i in(0,1):
        for l in open(f'J.{m}.10.{i}'):
            j=int(l.split()[0]);a,b=g['F',j],g['B',j];p='F' if a<b else'B'
            if min(a,b)>1:out.setdefault((p,m),[]).append(l);n[p]+=1
print(n)
for (p,m),L in out.items():
    for q in range(4):open(f'N.{p}.{m}.{q}','w').write(''.join(L[q::4]))
