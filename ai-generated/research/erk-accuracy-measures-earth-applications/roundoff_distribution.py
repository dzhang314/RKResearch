"""Predeclared independent-state ensemble for local deterministic arithmetic distributions.

All references use the *same rounded tableau and q-bit initial state/time/step*.
No true-solution solver needed to isolate arithmetic. Two q-bit implementations:
q-bit arithmetic throughout, or ideal RHS rounded only once per output component.
Only aggregates, independent replica summaries and reproducibility digest are retained.
"""
import argparse,gzip,hashlib,json,math,random,statistics as st,sys
from collections import defaultdict
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.integrate import solve_ivp
import gmpy2 as G
from earth_atlas import S as earth
from spatial_atmosphere import S as spatial

# Selected before seeing any distribution results. No biological or engineering optimization.
# Three independent source inventories, many mathematical formulations and dimensions.
PICKS={
 'earth':[
    'stommel-thermohaline','geoffroy-two-layer-ebm','green-ampt-ponded',
    'richards-vertical-column','superflex-m4','shallow-lake-phosphorus',
    'rate-state-fault','roering-hillslope'],
 'atlas':[
    'cart-pole','mathieu-parametric','fene-p-homogeneous-shear','binary-tray-transport',
    'shockley-rlc-branch','rosenbrock-gradient','brockett-double-bracket',
    'point-vortex-plane','resonant-three-wave-envelope','allen-cahn-periodic',
    'kdv-periodic','ramsey-optimal-growth'],
 'spatial':[
    'cbl-entrainment','kohler-aerosol-hygroscopic-growth','smoluchowski-brownian-aerosol',
    'saturated-parcel-lapse','shallow-ice-flux','hydrothermal-integral-plume',
    'tov-relativistic-star','stokes-polarized-transfer']}
# Entire additional source tranche is held out from the first distribution experiment
# and from the discovery/check of binary-binade variance normalization.
GAP_PICKS=['matrix-factor-learning','arclength-fold',
           'noncommuting-matrix-square-root','noncommuting-linear-time',
           'chaplygin-sleigh','lugre-friction-memory','piezoelectric-double-well',
           'flux-memory-rlc','capillary-bubble','stefan-moving-front',
           'thin-film-mobility','polygon-curvature-flow','becker-doering-closed',
           'optimal-velocity-ring','kaldor-investment-capital']
BITS=(11,24,53)
# First condition exactly the earlier step (a power-of-two fraction); the second is smaller
# and genuinely nonbinary in the original format. Each input step is rounded once to q bits.
STEP=(('base','1'),('tenth','9/80'))
MODES=('fullIncrement','oracleIncrement','fullState','oracleState')
FIELDS=('rms','median','p90','p95','centeredRms','biasNorm','zeroFraction','maximum')
HI=176;CHECK=240

def dnorm(v):return G.sqrt(sum(a*a for a in v)/len(v))

def prepared(tab,q,work):
    with G.context(precision=q):
        A,b=tab
        rows=tuple(tuple((j,G.mpq(G.mpfr(a))) for j,a in enumerate(row) if a) for row in A)
        weights=tuple((j,G.mpq(G.mpfr(a))) for j,a in enumerate(b) if a)
    with G.context(precision=work):
        Z=G.mpfr(0)
        ar=tuple(tuple((j,G.mpfr(a)) for j,a in row) for row in rows)
        br=tuple((j,G.mpfr(a)) for j,a in weights)
        clocks=tuple(sum((a for j,a in row),Z) for row in ar)
    return ar[:max(j for j,_ in br)+1],br,clocks

def field_checked(s):
    f=compile_model(s)
    i=s['id']
    def run(t,y):
        # Keep the stipulated smooth physical branches and all singular restrictions.
        if i=='stommel-thermohaline':assert y[1]>2*y[0]
        if i=='richards-vertical-column':assert all(0<a<1 for a in y)
        if i=='roering-hillslope':assert all(abs(z-w)<1 for z,w in zip((0,)+tuple(y),tuple(y)+(0,)))
        if i in ('rate-state-fault','green-ampt-ponded','kohler-aerosol-hygroscopic-growth','cbl-entrainment','hydrothermal-integral-plume','ramsey-optimal-growth'):
            assert min(y)>0
        if i=='tov-relativistic-star':assert 2*y[0]<G.mpfr(1)/2+t and min(y)>0
        if i in ('stefan-moving-front','thin-film-mobility','becker-doering-closed','optimal-velocity-ring'):assert min(y)>0
        if i=='capillary-bubble':assert y[0]>0
        if i=='lugre-friction-memory':assert y[1]>0
        if i=='noncommuting-matrix-square-root':assert y[0]>0 and y[2]>0 and y[0]*y[2]>y[1]**2
        out=f(t,y)
        assert all(G.is_finite(v) for v in out)
        return out
    return run

def points(s,f,draws):
    # Counter-seeded by model and independent half. Uniform independent relative
    # +/-1/8 IC jitter on nonzero coordinates; retain zero initial components.
    # Draw every phase independently over [0,2H]. No point is reused as an independent
    # model in inference; both halves and all precisions/meshes share the model.
    base=np.array([float(G.mpq(v)) for v in s['x0']]);H=float(G.mpq(s['h']))
    for half in range(2):
        seed=int.from_bytes(hashlib.sha256(('roundoff-state-ensemble-v1:'+s['id']+':'+str(half)).encode()).digest()[:16],'little')
        r=random.Random(seed)
        for j in range(draws//2):
            x=base*np.array([1+r.uniform(-.125,.125) for _ in base]);time=2*H*r.random()
            if s['id']=='arclength-fold':x[1]=x[0]-x[0]**3 # preserve root-locus constraint
            with G.context(precision=80):
                sol=solve_ivp(lambda q,y:np.asarray(f(G.mpfr(float(q)),tuple(G.mpfr(float(v)) for v in y)),float),(0,time),x,method='DOP853',rtol=2e-13,atol=3e-15)
            if not sol.success:raise RuntimeError((s['id'],half,j,sol.message))
            yield half,time,tuple(float(v) for v in sol.y[:,-1])

def step(f,t,y,h,tab,bits,oracle=False):
    A,b,c=tab
    with G.context(precision=bits):
        K=[];Z=G.mpfr(0);d=len(y)
        def comb(row):
            v=[Z]*d
            for j,a in row:
                v=[q+a*w for q,w in zip(v,K[j])]
            return tuple(h*q for q in v)
        for row,clock in zip(A,c):
            z=tuple(q+v for q,v in zip(y,comb(row))) if row else y
            tau=t+h*clock
            if oracle:
                with G.context(precision=HI):
                    value=f(tau,z)
                value=tuple(G.mpfr(a) for a in value)
            else:value=f(tau,z)
            K.append(value)
        inc=comb(b)
        return inc,tuple(q+w for q,w in zip(y,inc))

def stats(arr):
    # Each row contains a normalized signed component-error vector. RMS is over
    # states and components; percentiles are of per-state vector RMS norm.
    a=np.asarray(arr,dtype=float);assert a.ndim==2 and np.all(np.isfinite(a))
    mag=np.sqrt(np.mean(a*a,axis=1));m=a.mean(axis=0)
    return [float(z) for z in (np.sqrt(np.mean(mag*mag)),np.median(mag),np.quantile(mag,.90),np.quantile(mag,.95),np.sqrt(np.mean((a-m)**2)),np.sqrt(np.mean(m*m)),np.mean(mag==0),mag.max())]

def prep_all(ms):
    ans={}
    for m,meta in ms.items():
        for q in BITS:
            arr=[prepared(meta['tab'],q,n) for n in (q,HI,CHECK)]
            ans[m,q]=arr
    return ans

def run(i):
    src,s=MODELS[i];mdata=METHODS;f=field_checked(s);p=prep_all(mdata)
    ds=defaultdict(list);checkmax=0.;oraclemax=0.;ndraw=0;hsum=hashlib.sha256()
    for half,t0,y0 in points(s,f,OP.draws):
        for mesh,factor in STEP:
            for q in BITS:
                with G.context(precision=q):
                    t=G.mpfr(t0);y=tuple(G.mpfr(v) for v in y0);h=G.mpfr(G.mpq(s['h'])*G.mpq(factor))
                hsum.update(repr((half,mesh,q,str(t),tuple(map(str,y)),str(h))).encode()+b'\0')
                with G.context(precision=HI):
                    u=G.mpfr(2)**-q;fs=dnorm(f(t,y));si=abs(h)*u*fs;assert si>0
                for m in mdata:
                    low,hi,check=p[m,q]
                    I,Z=step(f,t,y,h,hi,HI)
                    J,W=step(f,t,y,h,low,q)
                    K,X=step(f,t,y,h,low,q,oracle=True)
                    with G.context(precision=HI):
                        # Output normalized by exact rounded-tableau reference state RMS.
                        sz=u*dnorm(Z);assert sz>0
                        data=[[(v-w)/si for v,w in zip(a,I)] for a in (J,K)]
                        data.extend([[(v-w)/sz for v,w in zip(a,Z)] for a in (W,X)])
                        for k,errors in zip(MODES,data):ds[m,q,mesh,k,half].append(tuple(map(float,errors)))
                        if ndraw==0:
                            I2,Z2=step(f,t,y,h,check,CHECK)
                            error=max(dnorm([v-w for v,w in zip(I2,I)])/si,dnorm([v-w for v,w in zip(Z2,Z)])/sz)
                            checkmax=max(checkmax,float(error))
        ndraw+=1
    out=[]
    for m in mdata:
        for q in BITS:
            for mesh,_ in STEP:
                for mode in MODES:
                    a=ds[m,q,mesh,mode,0];b=ds[m,q,mesh,mode,1];assert len(a)==len(b)==OP.draws//2
                    out.append([s['id'],m,q,mesh,mode]+[stats(z) for z in (a+b,a,b)])
    assert checkmax<1e-20,(s['id'],checkmax)
    return i,out,dict(id=s['id'],source=src,draws=ndraw,roundedInputDigest=hsum.hexdigest(),maxReferenceChangeOverUlp=checkmax)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--tables-dir',type=Path,required=True);parser.add_argument('--atlas-dir',type=Path,required=True);parser.add_argument('--draws',type=int,default=128);parser.add_argument('--jobs',type=int,default=3);parser.add_argument('--output',type=Path,required=True);parser.add_argument('--models',nargs='*');parser.add_argument('--published-only',action='store_true');parser.add_argument('--gap-catalog',type=Path,help='run the independent preregistered source holdout instead of initial 28 models');OP=parser.parse_args();assert OP.draws>=4 and OP.draws%2==0
    sys.path[:0]=[str(OP.tables_dir.resolve()),str(OP.atlas_dir.resolve())]
    from jet import compile_model
    from tables import load
    catalogs={'earth':earth,'atlas':json.loads((OP.atlas_dir/'catalog.json').read_text()),'spatial':spatial}
    MODELS=[];METHODS=load()
    if OP.published_only:METHODS={m:z for m,z in METHODS.items() if z['group']=='published'}
    layout=PICKS if not OP.gap_catalog else {'gap-holdout':GAP_PICKS}
    if OP.gap_catalog:catalogs['gap-holdout']=json.loads(OP.gap_catalog.read_text())
    for src,ids in layout.items():
        cat={s['id']:s for s in catalogs[src]}
        for key in ids:
            if OP.models is None or key in OP.models:MODELS.append((src,cat[key]))
    rows=[];info=[]
    with ProcessPoolExecutor(max_workers=OP.jobs) as pool:
        fs=[pool.submit(run,i) for i in range(len(MODELS))]
        # Preserve manifest order independently of worker completion order.
        for u in fs:
            i,r,meta=u.result();rows.extend(r);info.append(meta);print(MODELS[i][1]['id'],meta['draws'],meta['maxReferenceChangeOverUlp'],flush=True)
    ans=dict(columns=['id','method','bits','step','channel','all','firstHalf','secondHalf'],statistics=FIELDS,channels=MODES,methods={m:{k:z[k] for k in ('p','family','group')} for m,z in METHODS.items()},models=[dict(s,study=src) for src,s in MODELS],reference=info,steps=STEP,draws=OP.draws,mpfrVersion=G.mpfr_version(),data=rows)
    def compact(v):
        if isinstance(v,list):return [compact(x) for x in v]
        if isinstance(v,dict):return {k:compact(x) for k,x in v.items()}
        return float(f'{v:.10g}') if isinstance(v,float) else v
    OP.output.parent.mkdir(exist_ok=True,parents=True)
    with gzip.GzipFile(OP.output,'wb',mtime=0) as f:f.write(json.dumps(compact(ans),allow_nan=False,separators=(',',':')).encode())
