#!/usr/bin/env python3
"""MPFR precision sweep for the direct-Butcher roundoff benchmark."""
import json, os, math, random, statistics
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import gmpy2 as gp
import numpy as np
base=Path(__file__).resolve().parent
baseline=Path(os.environ.get("RK_BASE_MODULE",str(base.parent/"erk-roundoff-benchmark-experiments"/"experiment.py")))
if not baseline.exists():
    baseline=base.parent/"rk-roundoff-experiment"/"experiment.py"
spec=importlib.util.spec_from_file_location("baseline",baseline);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
methods=old.methods
N=16
BITS=(4,6,8,11,16,24,32,40,53,80,113)
REF=int(os.environ.get("RK_REFERENCE_BITS","192"))
SEED=20261205
rng=random.Random(SEED)
C=gp.mpfr
def cast(x):return C(gp.mpq(x.numerator,x.denominator)) if isinstance(x,F) else C(x)
def system(name,y):
    x=y[0]
    if name=="linear decay":return (-11*x,)
    if name=="damped rotation":
        z=y[1];return (-6*x-5*z,5*x-6*z)
    if name=="harmonic oscillator":
        z=y[1];return (z,-x)
    if name=="nonnormal transient":
        z=y[1];return (-2*x+32*z,-4*z)
    if name=="stiff separated modes":
        z=y[1];return (-96*x,-z)
    if name=="linear growth":return (x,)
    if name=="logistic":return (2*x*(1-x),)
    if name=="rational nonlinear decay":return (-x/(1+x*x),)
    if name=="pendulum":
        z=y[1];return (z,-gp.sin(x))
    if name=="Duffing":
        z=y[1];return (z,-x-x*x*x-z/8)
    if name=="van der Pol":
        z=y[1];return (z,(1-x*x)*z-x)
    if name=="Lotka–Volterra":
        z=y[1];return (x*(2-z),z*(x-1))
    if name=="Brusselator":
        z=y[1];w=x*x*z;return (1-3*x+w,2*x-w)
    if name=="Robertson-type kinetics":
        v,w=y[1:];d=x/16;transfer=(2**14)*v*w;reaction=(2**24)*v*v
        return (-d+transfer,d-transfer-reaction,reaction)
    if name=="Lorenz":
        v,w=y[1:];return (10*(v-x),x*(28-w)-v,x*v-cast(F(8,3))*w)
    if name=="forced oscillator":
        q,v=y[1:];return (C(1),v,-q-v/4+gp.cos(2*x))
    if name=="Kepler":
        z,v,w=y[1:];r2=x*x+z*z;den=r2*gp.sqrt(r2)
        return (v,w,-x/den,-z/den)
    raise KeyError(name)
# dyadic initial perturbations; all are exactly representable at even p=4.
# Frozen components remain at the listed value.
specs=[
("linear decay",F(1,8),64,[1],[1]),
("damped rotation",F(1,8),64,[1,F(1,4)],[1,1]),
("harmonic oscillator",F(1,8),96,[1,0],[1,1]),
("nonnormal transient",F(1,8),64,[F(1,2),1],[1,1]),
("stiff separated modes",F(1,64),128,[1,1],[1,1]),
("linear growth",F(1,16),64,[1],[1]),
("logistic",F(1,16),64,[F(1,2)],[1]),
("rational nonlinear decay",F(1,8),64,[1],[1]),
("pendulum",F(1,8),96,[1,0],[1,1]),
("Duffing",F(1,32),128,[1,F(1,4)],[1,1]),
("van der Pol",F(1,32),128,[1,0],[1,1]),
("Lotka–Volterra",F(1,32),128,[1,1],[1,1]),
("Brusselator",F(1,32),128,[1,1],[1,1]),
("Robertson-type kinetics",F(1,32768),128,[1,0,0],[1,0,0]),
("Lorenz",F(1,64),256,[1,1,1],[1,1,1]),
("forced oscillator",F(1,16),128,[0,1,0],[0,1,1]),
("Kepler",F(1,32),128,[1,0,0,1],[1,1,1,1])]
def init_states(centers,jitter):
    # independent discrete uniform coordinate offsets in {-1/4,-1/8,0,1/8,1/4}.
    return [tuple(F(b)+F(rng.randrange(-2,3),8)*j for b,j in zip(centers,jitter)) for _ in range(N)]
# Use strictly nonzero initial norm; all fixed centers guarantee it.
initial={name:init_states(b,j) for name,h,steps,b,j in specs}
with gp.context(precision=min(BITS),round=gp.RoundToNearest):
    assert all(gp.mpq(cast(x))==gp.mpq(x.numerator,x.denominator) for seq in initial.values() for row in seq for x in row)
# MPFR binary significand; exponent range is intentionally not IEEE FP8/half.
OUTPUT_LIMIT=2**30
STAGE_LIMIT=2**60
def cast_tableau(tab,h):
    A,b=tab
    return tuple(tuple(cast(x) for x in row) for row in A),tuple(cast(x) for x in b),cast(h)
def safe(y,limit):
    return all(gp.is_finite(v) and abs(v)<=limit for v in y)
def step(name,tab,y):
    A,b,h=tab;K=[];d=len(y)
    for i,row in enumerate(A):
        acc=[C(0)]*d
        for j in range(i):
            a=row[j]
            if a==0:continue
            kj=K[j]
            for l in range(d):acc[l]=acc[l]+a*kj[l]
        Y=tuple(y[l]+h*acc[l] for l in range(d))
        if not safe(Y,STAGE_LIMIT): return None,"stage runaway/nonfinite"
        k=system(name,Y)
        if not safe(k,STAGE_LIMIT):return None,"slope runaway/nonfinite"
        K.append(k)
    acc=[C(0)]*d
    for i,w in enumerate(b):
        if w==0:continue
        for l in range(d):acc[l]=acc[l]+w*K[i][l]
    Y=tuple(y[l]+h*acc[l] for l in range(d))
    if not safe(Y,OUTPUT_LIMIT):return None,"output runaway/nonfinite"
    return Y,None
def solve(name,tab,h,steps,start,bits):
    with gp.context(precision=bits,round=gp.RoundToNearest):
        table=cast_tableau(tab,h);y=tuple(cast(x) for x in start);hist=[]
        for _ in range(steps):
            y,why=step(name,table,y)
            if why:return hist,why
            hist.append(y)
        return hist,None
def error_stats(lo,hi,start):
    # Comparing MPFR values at reference precision, never at tested precision.
    with gp.context(precision=REF,round=gp.RoundToNearest):
        den=gp.sqrt(sum((cast(x)**2 for x in start),C(0)))
        if not lo:return None
        err=[gp.sqrt(sum(((a-b)**2 for a,b in zip(l,r)),C(0)))/den for l,r in zip(lo,hi)]
        return {"first":float(err[0]),"peak":float(max(err)),"final":float(err[-1])}
def median(vals):
    return statistics.median(vals) if vals else None
def main():
    out={"gmpy2":gp.version(),"mpfr":gp.mpfr_version(),"referenceBits":REF,"bits":BITS,"seed":SEED,
         "starts":N,"outputLimit":OUTPUT_LIMIT,"stageLimit":STAGE_LIMIT,
         "systems":[{"name":n,"h":str(h),"steps":steps,"starts":[[str(x) for x in row] for row in initial[n]]} for n,h,steps,b,j in specs],
         "methods":[]}
    z=-1+np.exp(1j*np.linspace(0,np.pi,60001))
    target=base/os.environ.get("RK_OUTPUT","sweep-results.json")
    # Each method checkpoint is flushed, but stages are independent.
    for m,tab in methods.items():
        sc,pk=old.score(tab,z)
        entry={"method":m,"diskScore":float(max(sc)),"diskPeak":float(max(pk)),"systems":{}}
        for name,h,steps,_,_ in specs:
            inits=initial[name];refs=[solve(name,tab,h,steps,x,REF) for x in inits]
            ref_ok=[i for i,(hist,why) in enumerate(refs) if why is None]
            ref_bad={reason:sum(why==reason for _,why in refs) for reason in sorted({why for _,why in refs if why is not None})}
            record={"ref_success":len(ref_ok),"ref_fail_reasons":ref_bad,"precisions":{}}
            for p in BITS:
                errors=[];fails={};cutsteps=[]
                for i in ref_ok:
                    lo,why=solve(name,tab,h,steps,inits[i],p)
                    if why:
                        fails[why]=fails.get(why,0)+1;cutsteps.append(len(lo));continue
                    e=error_stats(lo,refs[i][0],inits[i]);errors.append(e)
                row={"success":len(errors),"fail":sum(fails.values()),"reasons":fails,
                     "medianFailStep":median(cutsteps),"medianFirst":median([e["first"] for e in errors]),
                     "medianPeak":median([e["peak"] for e in errors]),"medianFinal":median([e["final"] for e in errors]),
                     "peak90":float(np.quantile([e["peak"] for e in errors],.9)) if errors else None}
                record["precisions"][str(p)]=row
            entry["systems"][name]=record
        out["methods"].append(entry)
        tmp=target.with_suffix(".tmp")
        tmp.write_text(json.dumps(out,indent=2,allow_nan=False)+"\n");tmp.replace(target)
        print(m, "reference successes",sum(v["ref_success"] for v in entry["systems"].values()),"of",N*len(specs),
            "p4 failure among referenced",sum(v["precisions"]["4"]["fail"] for v in entry["systems"].values()),flush=True)
if __name__=="__main__":main()
