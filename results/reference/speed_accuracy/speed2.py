import sys; sys.path[:0]=['/home/user/w/ref','/mnt/project-files/lean-decoder/third_party/guided-frontier/src']
import time,subprocess,numpy as np,stim,pymatching
from pathlib import Path
from google_run import load
from speed import merged
from tesseract_decoder import tesseract,utils
from guided_frontier import FrontierDecoder
S={'main':'2 .625 0 9 100 1e-4 1e-3 2 500 1e-5 12','accurate':'2 .625 0 9 200 1e-5 1e-4 2 1000 1e-6 12'}
G=Path('/home/user/w/g/google_105Q_surface_code_d3_d5_d7'); from refit import from_calibration
for pt,b,r,N,T,F in (('d5_at_q4_7','X','r50',1500,20,20),('d7_at_q6_7','X','r50',1000,5,8),('d5_at_q4_7','X','r90',800,0,0),('d7_at_q6_7','X','r90',500,0,0)):
    n=f'{pt}_{b}_{r}';e=G/pt/b/r;R=int(r[1:]);x,y,_,[(dem,_)]=load(e);dem=from_calibration(e,dem);x=x[:N].astype(np.uint8);y=y[:N];tag=f'{pt[:2]} {r}'
    M=pymatching.Matching.from_detector_error_model(dem,enable_correlations=True);M.decode(x[0],enable_correlations=True)
    t=time.perf_counter();[M.decode(q,enable_correlations=True) for q in x];print(tag,f'corr matching {(time.perf_counter()-t)/N/R*1e6:.1f} us/round',flush=True)
    f='/tmp/sp2';open(f,'w').write(''.join(f"{q.sum()} {' '.join(map(str,np.flatnonzero(q)))}\n" for q in x))
    for v,s in S.items():
        o=subprocess.run(['../lean3',f'/home/user/w/c/{n}.txt',f,*s.split()],capture_output=True,text=True,check=True);z=np.array(o.stdout.split(),float).reshape(-1,4)[:,2]/R
        print(tag,f'{v} mean {z.mean():.0f} median {np.median(z):.0f} p99 {np.percentile(z,99):.0f} us/round |',o.stderr.split(';')[1],flush=True)
    m=merged(dem)
    if F:
        for mode,k in(('whole',F),('css',10*F)):
            D=FrontierDecoder.from_dem(m,is_target_det=np.ones(m.num_detectors,bool) if mode=='whole' else None)
            D.decode_batch(x[:1],use_complementary=mode=='css');t=time.perf_counter();c=time.process_time();D.decode_batch(x[:k],use_complementary=mode=='css')
            print(tag,f'guided {mode} {(time.perf_counter()-t)/k/R*1e6:.0f} us/round wall, {(time.process_time()-c)/k/R*1e6:.0f} CPU ({k} shots)',flush=True)
    if T:
        D=tesseract.TesseractDecoder(tesseract.TesseractConfig(m,det_beam=15,beam_climbing=True,no_revisit_dets=True,pqlimit=200000,num_det_orders=16,det_order_method=utils.DetectorOrderMethod.Index))
        t=time.perf_counter();[D.decode(q.astype(bool)) for q in x[:T]];print(tag,f'tesseract {(time.perf_counter()-t)/T/R*1e6:.0f} us/round ({T} shots)',flush=True)
