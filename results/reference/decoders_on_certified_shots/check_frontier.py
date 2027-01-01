import sys,time,math
sys.path[:0]=['/tmp/w/tcode','/tmp/gf/fr','/tmp/w/ref/pkg']
import numpy as np, stim, frontier_run as f
from pathlib import Path
from google_run import model_text
from qecref import Certificates
D=Path(sys.argv[1]); s,i=sys.argv[2],int(sys.argv[3])
dem=stim.DetectorErrorModel.from_file(str(D/s/'model.dem'))
x=stim.read_shot_data_file(path=str(D/s/'detection_events.b8'),format='b8',num_detectors=dem.num_detectors)[i]
m=f.frontier_model(dem); c=Certificates.load(D/s/'certificates.csv')
base=sum(math.log1p(-float(r.split()[1])) for r in model_text(dem).strip().split('\n')[2:])
lo=[math.log(v)+base for v in (c.mass_0[i],c.mass_1[i])]; hi=[math.log(v+w)+base for v,w in ((c.mass_0[i],c.charge_0[i]),(c.mass_1[i],c.charge_1[i]))]
print(f"{s} {i} certificate: decision {c.decision[i]}, ln mass class 0 in [{lo[0]:.6f}, {hi[0]:.6f}], class 1 in [{lo[1]:.6f}, {hi[1]:.6f}], p1 in [{c.p1_low[i]:.6f}, {c.p1_high[i]:.6f}]",flush=True)
for K,dl in ((4096,12),(65536,18),(1000000,24),(4000000,30))[:int(sys.argv[4])]:
    t=time.time(); r=f.decode_frontier_committee(m,sum(1<<int(j) for j in np.flatnonzero(x)),K=K,Delta=dl,_engine='native_binary')
    a,b=r.terminal_log_masses[0],r.terminal_log_masses[1]
    print(f"{s} {i} Frontier K={K} Delta={dl}: {r.logical_hat}, ln mass {a:.6f}, {b:.6f}, p1 {1/(1+math.exp(a-b)):.6f}, widest {r.stats.max_pre_prune_state_count}, {time.time()-t:.0f} s",flush=True)
