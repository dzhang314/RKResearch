"""Controlled equal-B-series donor-grid experiment (no new ODE census credit).
Requires mpmath, numpy, sympy. Unbounded exponent binary nearest-even.
"""
from fractions import Fraction as F
import runpy
from pathlib import Path
import json, math, statistics
from mpmath import mp
from mpmath.libmp import from_rational, round_nearest

source = runpy.run_path(str(Path(__file__).with_name("polynomial-damping-picard.py")))
construct, trees, factorial, dot = (source[k] for k in ("construct", "trees", "factorial", "dot"))
grids = {
    "centered": [F(i,2) for i in range(-3,4)],
    "integer": list(map(F,range(-3,4))),
    "unit": [F(i,6) for i in range(7)],
    "near-origin": [F(i,32) for i in range(-3,4)],
    "clustered": [F(0)]+[F(1)+F(i,32) for i in range(6)],
}
def cast(x,q):
    x=F(x)
    return mp.make_mpf(from_rational(x.numerator,x.denominator,q,round_nearest))
def fx(x):
    sign, mantissa, exponent, _ = x._mpf_
    return (-1 if sign else 1)*F(mantissa)*F(2)**exponent

# Rational RHSs, dyadic initial data, common interval [0,1].
def rhs(name,t,y):
    if name=="decay": return [-2*y[0]]
    if name=="oscillator": return [y[1],-4*y[0]]
    if name=="logistic": return [y[0]*(1-y[0])]
    if name=="predator-prey": return [y[0]*(1-y[1]),y[1]*(y[0]-1)]
    if name=="forced-linear": return [t*t-(1+t)*y[0]]
    if name=="damped-oscillator": return [y[1],-2*y[0]-(1+t)*y[1]]
    if name=="brusselator": return [1-3*y[0]+y[0]*y[0]*y[1],2*y[0]-y[0]*y[0]*y[1]]
    if name=="riccati": return [t-y[0]*y[0]]
    raise ValueError(name)
initial = {"decay":[1],"oscillator":[1,0],"logistic":[F(1,4)],
           "predator-prey":[F(3,2),F(1,2)],"forced-linear":[F(1,2)],
           "damped-oscillator":[1,0],"brusselator":[1,F(3,2)],"riccati":[F(1,2)]}
def prepare(A,b,p):
    return ([[ (j,cast(v,p)) for j,v in enumerate(row) if v] for row in A],
            [(j,cast(v,p)) for j,v in enumerate(b) if v])
def solve(A,b,model,N,p):
    with mp.workprec(p):
        a,bb=prepare(A,b,p)
        # Mathematical row sums of stored A, rounded once in working precision.
        c=[cast(sum(row),p) for row in A]
        h=mp.mpf(1)/N
        y=[cast(v,p) for v in initial[model]]; dim=len(y)
        for n in range(N):
            t=n*h; K=[]
            for i,row in enumerate(a):
                Y=[y[d]+sum(v*K[j][d] for j,v in row) for d in range(dim)]
                K.append([h*v for v in rhs(model,t+h*c[i],Y)])
            y=[y[d]+sum(v*K[j][d] for j,v in bb) for d in range(dim)]
            if any(not mp.isfinite(v) or abs(v)>mp.mpf(2)**100 for v in y):
                return None
        return y
def metrics(A,b,q):
    with mp.workprec(q):
        aq=[[fx(cast(v,q)) for v in row] for row in A]
        bq=[fx(cast(v,q)) for v in b]
    return aq,bq,{"sum_b_leakage":float(abs(sum(bq)-1)),
                   "delta_b_l1":float(sum(abs(v-w) for v,w in zip(b,bq))),
                   "delta_A_row_l1":float(max(sum(abs(v-w) for v,w in zip(r,s)) for r,s in zip(A,aq)))}
def diff(x,y):
    if x is None or y is None: return None
    with mp.workprec(160): return float(max(abs(a-b) for a,b in zip(x,y)))
def check_scaling():
    checks=0
    for p in range(2,8):
        for r in range(3):
            m=p+r+1
            nodes=[F(i-m//2,2) for i in range(m)]
            A,b,c=construct(p,r,nodes)
            for alpha in (F(1,2),F(1,16),F(2)):
                Aq,bq,cq=construct(p,r,[alpha*v for v in nodes])
                assert Aq==[[alpha*v for v in row] for row in A]
                assert cq==[alpha*v for v in c]
                checks+=1
    return checks

def report():
    from functools import lru_cache
    from scipy.stats import spearmanr
    rows=[];stats={}; checks=0; refmax=0.0
    for grid,nodes in grids.items():
        A,b,c=construct(5,1,nodes); s=len(b)
        @lru_cache(None)
        def phi(t):
            v=[F(1)]*s
            for u in t:
                v=[x*dot(row,phi(u)) for x,row in zip(v,A)]
            return v
        for n in range(1,8):
            for t in trees(n):
                assert dot(b,phi(t)) == (F(1,factorial(t)) if n<=5 else 0)
                checks+=1
        stat={"b_l1":float(sum(map(abs,b))),"b_l2":math.sqrt(float(sum(v*v for v in b))),
              "A_row_l1":float(max(sum(map(abs,row)) for row in A)),
              "weighted_row_l1":float(sum(abs(v)*sum(map(abs,row)) for v,row in zip(b,A)))}
        stat["grade8_max_defect"]=float(max(abs(factorial(t)*dot(b,phi(t))-1) for t in trees(8)))
        stats[grid]=stat
        print(grid,stat,flush=True)
        for model in initial:
            for N in (16,64):
                intended=solve(A,b,model,N,224)
                assert intended is not None
                # Independent high precision reference on the full grid.
                ref=diff(intended,solve(A,b,model,N,272))
                assert ref is not None and ref < 2.0**-95,(grid,model,N,ref)
                refmax=max(refmax,ref)
                for q in (11,24,53):
                    aq,bq,m=metrics(A,b,q)
                    stored=solve(aq,bq,model,N,224)
                    native=solve(aq,bq,model,N,q)
                    if stored is not None:
                        ref=diff(stored,solve(aq,bq,model,N,272))
                        assert ref is not None and ref < 2.0**-95,(grid,model,N,q,ref)
                        refmax=max(refmax,ref)
                    rows.append(dict(grid=grid,model=model,N=N,q=q,**stat,**m,
                        coefficient=diff(stored,intended),arithmetic=diff(native,stored),
                        combined=diff(native,intended)))
    # Within identical model, N, q: ranks between donor grids, not ODE counts.
    result={"matrix_scaling_checks":check_scaling(),"maximum_reference_discrepancy":refmax,"rooted_tree_checks":checks,"panel":stats,"runs":rows,"rank_summary":{}}
    for q in (11,24,53):
        result["rank_summary"][str(q)]={}
        for channel in ("coefficient","arithmetic","combined"):
            for score in ("b_l1","b_l2","A_row_l1","weighted_row_l1","sum_b_leakage","delta_b_l1","delta_A_row_l1"):
                cor=[]
                for model in initial:
                    for N in (16,64):
                        z=[r for r in rows if r["q"]==q and r["model"]==model and r["N"]==N and r[channel] is not None]
                        if len(z)<3 or len({r[score] for r in z})<2 or len({r[channel] for r in z})<2:continue
                        cor.append(float(spearmanr([r[score] for r in z],[r[channel] for r in z]).statistic))
                result["rank_summary"][str(q)][channel+" "+score]={"median":statistics.median(cor) if cor else None,"groups":len(cor)}
    out=Path(__file__).with_name("equal-series-roundoff.json")
    with out.open("w") as f:
        header={k:v for k,v in result.items() if k!="runs"}
        f.write(json.dumps(header,indent=2)[:-2]+',\n  "runs": [\n')
        f.write(',\n'.join('    '+json.dumps(r,separators=(',',':')) for r in rows))
        f.write('\n  ]\n}\n')
    print(checks,"tree checks",len(rows),"runs")
    for q in (11,24,53):
        print(q)
        for grid in grids:
            z=[r for r in rows if r["q"]==q and r["grid"]==grid]
            print(grid,[statistics.median([r[c] for r in z if r[c] is not None]) if any(r[c] is not None for r in z) else None for c in ("coefficient","arithmetic","combined")],sum(r["combined"] is None for r in z))
        print(result["rank_summary"][str(q)])
if __name__=="__main__":report()
