"""Nondefault contextual diagnostic for the small-step independent perturbation model.

This does not rerun method trajectories. It regenerates the fixed ensemble of initial states
from roundoff_distribution.py and estimates Jacobian-weighted relative stage argument scales.
The model deliberately excludes correlated RNE effects and RHS internal arithmetic.
"""
import argparse,json,gzip,math,sys
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import gmpy2 as G
import roundoff_distribution as R
from roundoff_distribution_analysis import Panel,merge_scores

def rscale(f,t,y):
    with G.context(precision=R.HI):
        eps=G.mpfr(2)**-48;v=f(t,y);norm=sum(a*a for a in v);assert norm>0
        r2=G.mpfr(0)
        for j,a in enumerate(y):
            if not a:continue
            yp=list(y);ym=list(y);yp[j]=a*(1+eps);ym[j]=a*(1-eps)
            r2+=sum(((u-w)/(2*eps))**2 for u,w in zip(f(t,yp),f(t,ym)))
        rtime=sum(((u-w)/(2*eps))**2 for u,w in zip(f(t*(1+eps),y),f(t*(1-eps),y))) if t else G.mpfr(0)
        return float(r2/norm),float(rtime/norm)

def run(s):
    f=R.field_checked(s);res={q:[] for q in R.BITS}
    for half,t0,y0 in R.points(s,f,RAW['draws']):
        for q in R.BITS:
            with G.context(precision=q):t=G.mpfr(t0);y=tuple(G.mpfr(v) for v in y0)
            res[q].append(rscale(f,t,y))
    return s['id'],{q:[float(v) for v in np.mean(res[q],axis=0)] for q in R.BITS}

def pred(panel,coeff,rho,kind,mode='oracleIncrement'):
    A=panel.value(mode,'rms');Y=panel.sign(A)[...,0]
    model=[]
    for key in panel.cases:
        Q=[]
        for q in panel.q:
            a,b=rho[key][q]
            H=[]
            for mesh in panel.mesh:
                # Under independent bounded relative errors, variance <=u^2/3 times energy
                # in the uniform-relative idealisation. A non-dyadic h multiplication
                # contributes the output-relative variance (approximately one).
                H.append([math.sqrt((c[0]**2+c[1]**2+(mesh!='base')+c[2]**2*(a if kind=='conditioned' else 1)+c[3]**2*(b if kind=='conditioned' else 0))/3) for c in (coeff[m] for m in panel.methods)])
            Q.append(H)
        model.append(Q)
    model=np.asarray(model,float);Z=panel.sign(np.repeat(model[...,None],3,axis=-1))[...,0];f=panel.diagnostics(Y,Z,True)
    # Median log-ratio per method and case. Ratios are descriptive for the empirical ensemble.
    actual=A[...,0]
    from roundoff_distribution_analysis import bw,weighted_quantiles
    w=bw(panel.keys)[:,None,None,None]*bw([(panel.families[m],) for m in panel.methods])[None,None,None,:]/len(panel.q)/len(panel.mesh)
    f['log2ObservedOverIdealEnergyRelativeUniform']=weighted_quantiles(np.log2(actual/model),w)
    # Uniform absolute phase and relative mantissa: E[epsilon^2]/u^2=1/6, assuming
    # normalized sensitivities×operand magnitudes decoupled from mantissa, not a true RNE law.
    f['observedOverIdealEnergyBinade']=[2**(x+.5) for x in f['log2ObservedOverIdealEnergyRelativeUniform']]
    return f

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--input',type=Path,required=True);p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--atlas-dir',type=Path,required=True);p.add_argument('--constant',type=Path,required=True);p.add_argument('--theory',type=Path,required=True);p.add_argument('--jobs',type=int,default=3);p.add_argument('--output',type=Path,required=True);OP=p.parse_args()
    sys.path[:0]=[str(OP.tables_dir.resolve()),str(OP.atlas_dir.resolve())]
    from jet import compile_model
    R.compile_model=compile_model
    from tables import load
    RAW=json.load(gzip.open(OP.input,'rt'))
    rho={}
    with ProcessPoolExecutor(max_workers=OP.jobs) as pool:
        for k,v in pool.map(run,RAW['models']):rho[k]=v;print(k,{q:[round(x,4) for x in v0] for q,v0 in v.items()},flush=True)
    th=json.loads(OP.theory.read_text());coef={}
    for m,info in load().items():
        A,b=info['tab'];s=th[m]['rms']
        time2=float(sum(w*w for row,w in zip(A,b) if sum(row)!=0))
        coef[m]=[s['outputEnergy'],s['bNorm2Energy'],s['stageAddEnergy'],math.sqrt(time2)]
    score,base=merge_scores(OP.tables_dir,OP.constant,OP.theory)
    out={'scales':rho,'scores':{}}
    for pos in (False,True):
        panel=Panel(RAW,score,base,5,'published',pos)
        k='positive' if pos else 'all'
        out['scores'][k]={mode:pred(panel,coef,rho,mode) for mode in ('conditioned','static')}
        out['scores'][k]['fullIgnoringRHSInternal']=pred(panel,coef,rho,'conditioned',mode='fullIncrement')
        print(k,{m:(v['concordance'],v['observedOverIdealEnergyBinade']) for m,v in out['scores'][k].items()},flush=True)
    OP.output.write_text(json.dumps(out,allow_nan=False,sort_keys=True,indent=1)+'\n')
