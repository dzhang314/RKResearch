"""Run the fixed new-source catalogue with the published numerical kernels."""
from pathlib import Path
import sys,math,json,os
import numpy as np
import gmpy2 as G
B=Path(__file__).resolve().parent
W=Path(os.environ.get('RK_WORKSPACE',str(B.parents[1]))).resolve()
ATLAS=Path(os.environ.get('RK_ATLAS',str(W/'rk-accuracy-benchmark-lane'/'structure_atlas'))).resolve()
THEORY=Path(os.environ.get('RK_COVERAGE',str(W/'rk-accuracy-theory-lane'/'coverage'))).resolve()
ROUNDOFF=Path(os.environ.get('RK_ROUNDOFF',str(B.parent/'rk4-optima-roundoff'))).resolve()
OPTIMA=Path(os.environ.get('RK_OPTIMA',str(W/'rk-accuracy-theory-lane'/'rk4-optima-empirical'/'tables.json'))).resolve()
DIST=Path(os.environ.get('RK_DISTRIBUTION',str(B.parent))).resolve()
sys.path[:0]=list(map(str,(ROUNDOFF,ATLAS,THEORY,DIST)))
import jet,multijet
import local as L
import tableaux as T
import roundoff_distribution as R
R.HI=256
def logtime(x):
    if not isinstance(x,jet.J):return G.log(x)
    a=x.a;p=len(a)-1
    if not p:return jet.J([G.log(a[0])])
    d=jet.J([(k+1)*a[k+1] for k in range(p)])
    q=(d/jet.J(a[:-1])).a
    return jet.J([G.log(a[0])]+[q[k-1]/k for k in range(1,p+1)])
def logmixed(x):
    if not isinstance(x,multijet.Jet):return math.log(x)
    a=x.a[0];return x.compose([math.log(a)]+[(-1)**(k-1)/(k*a**k) for k in range(1,x.n+1)])
jet.fun['log']=logtime;multijet.FUNC['log']=logmixed
def field(sp):
    f=jet.compile_model(sp);guards=set(sp['guard'])
    def get(a):return a.a[0] if isinstance(a,jet.J)else a
    def run(t,y):
        v=tuple(map(get,y))
        if 'positive' in guards:assert min(v)>0,(sp['id'],v)
        if 'ordered-separated' in guards:assert v[1]-v[0]>G.mpq(1,20) and v[2]-v[1]>G.mpq(1,20),(sp['id'],v)
        if 'positive-loading' in guards:assert v[1]>0 and v[2]>0
        if 'positive-definite' in guards:assert v[0]>0 and v[1]>0 and v[0]*v[1]>v[2]*v[2]
        if 'water-depth' in guards or 'temperature-positive' in guards:assert min(v[:3])>0
        if 'positive-density' in guards:assert v[2]>0
        # Orthogonality is an exact-flow invariant, not a requirement imposed on ERK stages.
        out=f(t,y)
        assert all(G.is_finite(get(a)) for a in out)
        return out
    return run
R.field_checked=field
S=json.loads((B/'catalog.json').read_text())
TABS,META=T.load(OPTIMA)
NAMES=tuple(TABS)
TREES=T.trees(5)
REL=[T.residual(a)[5]for a in TABS.values()]
E=[[r/(T.fac(t)*T.sym(t))for t,r in zip(TREES,rr)]for rr in REL]
C=np.array([[float(sum(tab[0][i]))for i in (1,2)]for tab in TABS.values()])
def signed(tab):
    A,b=tab;c=[sum(row) for row in A];d=[sum(a*x for a,x in zip(row,c)) for row in A]
    U=(5*c[1]-2)/2;V=(5*c[2]-3)/3;W=-(12*U*V+2*U-3*V+2)/15;Q=20*sum(z*x*x for z,x in zip(b,d))-1
    # Order-5 weights in exact published identity order; check the identities independently.
    mul=lambda x,y:[a*b for a,b in zip(x,y)]
    ap=lambda x:[sum(z*v for z,v in zip(row,x))for row in A]
    bv=lambda x:sum(z*v for z,v in zip(b,x))
    ac=ap(c);a2c=ap(ac)
    ws=[bv(ap(a2c)),bv(mul(c,a2c)),bv(ap(ap(mul(c,c)))),bv(mul(c,ap(mul(c,c)))),
        bv(ap(mul(c,ac))),bv(mul(mul(c,c),ac)),bv(ap(mul(mul(c,c),c))),
        bv(mul(mul(c,c),mul(c,c))),bv(mul(ac,ac))]
    target=[-1,G.mpq(1,4),U,-U/4,V,-V/4,W,-W/4,Q]
    assert [v*g-1 for v,g in zip(ws,(120,30,60,15,40,10,20,5,20))]==target
    return [float(z) for z in (U,V,W,Q)]
X=np.array(list(map(signed,TABS.values())))
EP=np.array([[float(v)for v in r]for r in E])
def grade5(f,t,y):
    with G.context(precision=192):
        z=[[G.mpfr(v)]for v in y];tt=G.mpfr(t)
        for k in range(5):
            tj=jet.J([tt]+([1]+[0]*(k-1)if k else []));q=f(tj,[jet.J(a)for a in z])
            for i,p in enumerate(q):
                a=p.a[k]if isinstance(p,jet.J)else (p if not k else 0)
                z[i].append(G.mpfr(a)/(k+1))
        return np.array([float(v[-1])for v in z])
def principal(sp,f,t,y):
    ff,clock=multijet.compile_case(sp);yy=np.array([float(z)for z in y]+([float(t)]if clock else []));d=multijet.derivatives(ff,yy);dim=len(y)
    L0=np.stack([d(t0)[:dim]for t0 in TREES],axis=1)
    L1=L0/np.array([T.fac(t0)*T.sym(t0)for t0 in TREES])[None,:]
    exact=grade5(f,t,y);err=np.linalg.norm(L1.sum(axis=1)-exact)/(np.linalg.norm(L1,axis=0).sum()+np.linalg.norm(exact)+1e-300)
    assert err<3e-10,(sp['id'],err)
    vectors=L0@EP.T/math.sqrt(dim)
    pred=np.linalg.norm(vectors,axis=0)
    linear={}
    for n in (8,14):
        vv=vectors[:,:n];mu=vv.mean(axis=1,keepdims=True);dev=vv-mu
        first=(2*np.sum(mu*dev,axis=0));quad=np.sum(dev*dev,axis=0)
        loss=pred[:n]**2;d=loss-loss.mean()
        # Exact polarization identity, evaluated numerically.
        assert np.linalg.norm(d-first-quad+quad.mean())<1e-12*max(np.linalg.norm(loss),1e-300)
        linear[str(n)]=first.tolist()
    # Cancellation condition for principal prediction; do not rely on numerically unresolved zeros.
    scale=np.linalg.norm(L0,axis=0)@np.abs(EP.T)/math.sqrt(dim)
    cancellation=pred/np.maximum(scale,1e-300)
    return pred,float(err),cancellation,linear
