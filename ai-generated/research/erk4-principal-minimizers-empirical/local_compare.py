#!/usr/bin/env python3
"""Reuse 48 prior structural-atlas formulations; no new applications counted.

High-precision one-step state/increment and quadratic-invariant errors,
principal B-series prediction, exact coefficient rounding isolation.
"""
from pathlib import Path
import sys,os,ast,json,gzip,math,argparse,hashlib
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict
from functools import lru_cache
import numpy as np
import gmpy2 as G
B=Path(__file__).resolve().parent
A=Path(os.environ.get('RK_ATLAS',str(B.parents[1]/'rk-accuracy-benchmark-lane'/'structure_atlas'))).resolve()
C=Path(os.environ.get('RK_COVERAGE',str(B.parent/'coverage'))).resolve()
sys.path.insert(0,str(A));sys.path.insert(0,str(C))
import local as L
import jet
import multijet
DATA=json.loads((B/'tables.json').read_text());NAMES=('classical','three-eighths','relative-lex','relative-L1','relative-L2','conventional-lex','conventional-L1','conventional-L2')
TREE=[ast.literal_eval(t)for t in DATA['tree_order']]
T={n:(tuple(tuple(G.mpq(z)for z in row)for row in d['tableau'][0]),tuple(G.mpq(x)for x in d['tableau'][1]))for n,d in DATA['methods'].items()}
E=np.array([[float(G.mpq(v))for v in DATA['methods'][n]['errors']]for n in NAMES])
R=np.array([[float(G.mpq(v))for v in DATA['methods'][n]['residuals']]for n in NAMES])
STATES=json.loads((A/'states.json').read_text())
CAT=[s for s in L.S if s['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer')]
assert len(CAT)==len({s['duplicate_group']for s in CAT})==48
P=(11,24,53)
# Globally conserved quadratic observables from previous geometric packet.
# Rayleigh gradient preserves on the sphere only, so keep a separate stratum.
def observe(name,y):
    if name=='spherical-pendulum-extrinsic':x,z,q,u,v,w=y;return (x*v-z*u,)
    if name=='toda-open-four':return (2*sum(x*x for x in y[:3])+sum(x*x for x in y[3:]),)
    if name=='point-vortex-plane':x,z,u,v,a,b=y;return (x*x+z*z+2*(u*u+v*v)-a*a-b*b,)
    if name in ('landau-lifshitz-single-spin','cubic-nls-periodic','rayleigh-gradient-sphere'):return (sum(x*x for x in y),)
    if name=='brockett-double-bracket':a,b,c,d,e,f=y;return (a*a+d*d+f*f+2*(b*b+c*c+e*e),)
    if name=='resonant-three-wave-envelope':a,b,c,d,e,f=y;l=a*a+b*b;return (l-c*c-d*d,l+e*e+f*f)
    return ()
KEEP={'spherical-pendulum-extrinsic','toda-open-four','point-vortex-plane','landau-lifshitz-single-spin','brockett-double-bracket','resonant-three-wave-envelope','cubic-nls-periodic','rayleigh-gradient-sphere'}
def taylor_grade5(f,t,y):
    with G.context(precision=192):
        z=[[G.mpfr(v)]for v in y];tt=G.mpfr(t)
        for k in range(5):
            tj=jet.J([tt]+([1]+[0]*(k-1)if k else []));q=f(tj,[jet.J(a)for a in z])
            for i,p in enumerate(q):
                a=p.a[k]if isinstance(p,jet.J)else (p if not k else 0)
                z[i].append(G.mpfr(a)/(k+1))
        return np.array([float(v[-1])for v in z])
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*math.prod(map(fac,t))
@lru_cache(None)
def sym(t):
    from collections import Counter
    return math.prod(map(sym,t))*math.prod(math.factorial(v)for v in Counter(t).values())
def principal(sp,ff,t,y):
    f,clock=multijet.compile_case(sp);yy=np.array([float(z)for z in y]+([float(t)]if clock else []));d=multijet.derivatives(f,yy);dim=len(y)
    L0=np.stack([d(t)[:dim] for t in TREE],axis=1)
    # The sum of exact elementary differential coefficients is fifth
    # Taylor coefficient; this independently checks derivative/tree order.
    L1=L0/np.array([fac(t)*sym(t)for t in TREE])[None,:]
    exact=taylor_grade5(ff,t,y);err=np.linalg.norm(L1.sum(axis=1)-exact)/(np.linalg.norm(L1,axis=0).sum()+np.linalg.norm(exact)+1e-300)
    assert err<3e-10,(sp['id'],err)
    pred=np.linalg.norm(L0@E.T,axis=0)/math.sqrt(dim)
    return pred,float(err),np.linalg.norm(L1,axis=0).tolist()
def tab_sparse(T,p):return L.qt(T,p)
def run(sp):
    name=sp['id'];f=L.compile_model(sp);rec=STATES[name];rows=[];refs=[];maximum=0.
    with G.context(precision=352):
        H=jet.num(sp['h']);x0=[jet.num(z)for z in sp['x0']]
        Q0=observe(name,x0)
        if name in KEEP:assert Q0 and all(Q0)
        for state in (0,1):
            # State0 uses original exact/dyadic ICs; state1 reuses the
            # previously stored high-precision flow point, not a new model.
            t=jet.num(rec['t'][state]);y=tuple(x0)if state==0 else tuple(jet.num(z)for z in rec['x'][state])
            pr,jerr,scale=principal(sp,f,t,y);qbase=observe(name,y)
            for div in (1,2):
                h=H/div;truth,diff,sub=L.ref(f,t,y,h);nd=L.check(f,t,y,h,truth);iv=tuple(z-w for z,w in zip(truth,y))
                assert nd<1e-10*(1+float(L.norm(truth))),(name,nd)
                refs.append((state,div,float(diff),float(nd),sub,jerr,scale))
                for i,n in enumerate(NAMES):
                    tab=T[n];hi=L.fieldstep(f,t,y,h,tab_sparse(tab,352),352)
                    lower=L.fieldstep(f,t,y,h,tab_sparse(tab,256),256)
                    agree=L.dif(hi,lower)
                    # A replay at independent arithmetic precision. Not a
                    # validated enclosure for nonlinear transcendental math.
                    assert agree<G.mpfr(2)**-238*(1+L.norm(hi)),(name,n,str(agree))
                    tr=L.dif(hi,iv);maximum=max(maximum,float(agree/(1+L.norm(hi))))
                    floor=tr<=64*(G.mpfr(diff)+G.mpfr(2)**-238*(1+L.norm(truth)))
                    g=[]
                    if qbase:
                        oo=observe(name,[a+b for a,b in zip(y,hi)])
                        g=[float(abs(a-b)/abs(c)) for a,b,c in zip(oo,qbase,Q0)]
                    qd={}
                    for q in P:
                        with G.context(precision=q):yq=tuple(G.mpfr(z)for z in y)
                        tb=tab_sparse(tab,q)
                        cf=L.fieldstep(f,t,y,h,tb,352)
                        ini=L.fieldstep(f,t,yq,h,tb,352)
                        lo=L.fieldstep(f,t,yq,h,tb,q)
                        vals=[float(L.dif(cf,hi)),float(L.dif(ini,cf)),float(L.dif(lo,ini)),float(L.dif(lo,iv))]
                        qd[str(q)]=vals if all(map(math.isfinite,vals))else None
                    rows.append(dict(state=state,div=div,method=n,trunc=float(tr),principal=float(pr[i]*float(h)**5),ref_floor=bool(floor),invariants=g,rounded=qd))
    return name,dict(domain=sp['domain'],subtype=sp['subtype'],tags=sp['tags'],rows=rows,refs=refs,max_precision_disagreement=maximum)
def main():
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--ids',nargs='*');op=p.parse_args()
    multijet.sanity();specs=[s for s in CAT if not op.ids or s['id']in op.ids]
    out={}
    with ProcessPoolExecutor(max_workers=op.workers) as po:
        for name,rec in po.map(run,specs):
            out[name]=rec;print(name,len(rec['rows']),'ref floors',sum(r['ref_floor']for r in rec['rows']),'max precision gap',rec['max_precision_disagreement'],flush=True)
            # compact local evidence; main run can resume by IDs if needed
            with gzip.GzipFile(B/'local-results.json.gz','wb',mtime=0) as f:f.write(json.dumps(out,separators=(',',':'),allow_nan=False).encode())
    print('Atlas',len(out),'prior formulations,',sum(len(z['rows'])for z in out.values()),'high-precision one-step errors',flush=True)
if __name__=='__main__':main()
