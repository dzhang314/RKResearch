#!/usr/bin/env python3
"""Independent hand-selected source holdout, MPFR deterministic arithmetic RMS."""
from common import *
import simulate
from scipy.integrate import solve_ivp
from concurrent.futures import ProcessPoolExecutor
import argparse,gzip,random,hashlib
from collections import defaultdict
BITS=(11,24,53)
def point_ensemble(sp,f,draws):
    base=np.array([float(G.mpq(v))for v in sp['x0']]);h0=float(G.mpq(sp['h']))
    for half in range(2):
        sd=int.from_bytes(hashlib.sha256(('rk4-signed-new-holdout-v1:'+sp['id']+':'+str(half)).encode()).digest()[:16],'little');rng=random.Random(sd)
        for i in range(draws//2):
            y=base*np.array([1+rng.uniform(-.125,.125)for _ in base]);t=2*h0*rng.random()
            if 'orthogonal-initial'in sp['guard']:
                Q=base[:9].reshape(3,3).copy()
                for a,b in ((0,1),(0,2),(1,2)):
                    theta=rng.uniform(-.125,.125);c,s=math.cos(theta),math.sin(theta)
                    U=np.eye(3);U[a,a]=U[b,b]=c;U[a,b]=-s;U[b,a]=s
                    Q=Q@U
                assert np.linalg.norm(Q.T@Q-np.eye(3))<1e-14
                y[:9]=Q.reshape(-1)
            if sp['id']=='graph-log-mean-transport':y=y*base.sum()/y.sum()
            with G.context(precision=80):
                sol=solve_ivp(lambda t,x:np.asarray(f(G.mpfr(float(t)),tuple(G.mpfr(float(v))for v in x)),float),(0,t),y,rtol=2e-13,atol=3e-15,method='DOP853')
            assert sol.success,(sp['id'],half,i,sol.message)
            yield half,t,tuple(map(float,sol.y[:,-1]))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=2);p.add_argument('--draws',type=int,default=128);p.add_argument('--ids',nargs='*');p.add_argument('--output',type=Path,default=B/'arithmetic.json.gz');OP=p.parse_args();assert OP.draws>=4 and OP.draws%2==0
    simulate.OP=OP;simulate.R=R;simulate.TABS=TABS;simulate.META=META;simulate.BITS=BITS;simulate.point_ensemble=point_ensemble
    rows=[];info=[]
    with ProcessPoolExecutor(max_workers=OP.jobs)as pool:
        for name,rr,z in pool.map(simulate.run,[s for s in S if not OP.ids or s['id']in OP.ids]):
            rows.extend(rr);info.append(z);print(name,len(rr),'max ref',z['referenceCheck'],'failed',len(z['failures']),flush=True)
            ans=dict(columns=['id','method','bits','mesh','channel','nFirst','nSecond','allStats','rmsFirst','rmsSecond'],statistics=simulate.STATS,channels=simulate.CHANNELS,bits=BITS,steps=simulate.STEPS,methods=META,models=S,draws=OP.draws,reference=info,data=rows)
            with gzip.GzipFile(OP.output,'wb',mtime=0)as f:f.write(json.dumps(ans,allow_nan=False,separators=(',',':')).encode())
    print('Complete source holdout',len(info),'models',len(rows),'aggregates',sum(z['draws']for z in info),'state draws',flush=True)
