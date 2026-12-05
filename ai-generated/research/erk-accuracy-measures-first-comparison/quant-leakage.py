"""Exact asymptotic binary quantization leakage: order one and two."""
from holdout import *
from fractions import Fraction as F
from functools import lru_cache
import importlib.util
from math import gcd,lcm
spec=importlib.util.spec_from_file_location("period",Path(__file__).parent/'quant-period.py');P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
@lru_cache(None)
def residue_seq(x):
    arr,L=P.data((x,))
    if not arr:return (0,),F(0)
    d,r,k=arr[0];seq=[]
    if L>2000000:raise OverflowError(f"individual period {L}")
    for _ in range(L):
        seq.append((d-r) if 2*r>d else -r);r=2*r%d
    return tuple(seq),k/d
@lru_cache(None)
def sums(x,g):
    seq,k=residue_seq(x);a=[0]*g
    for i,v in enumerate(seq):a[i%g]+=v
    return a,k
@lru_cache(None)
def covariance(x,y):
    a,k=residue_seq(x);b,l=residue_seq(y)
    if not k or not l:return F(0)
    g=gcd(len(a),len(b));u,_=sums(x,g);v,_=sums(y,g)
    return k*l*F(sum(i*j for i,j in zip(u,v)),lcm(len(a),len(b)))
def variance(terms):
    terms=[(x,g) for x,g in terms if x and g]
    return sum((g*h*covariance(x,y) for x,g in terms for y,h in terms),F(0))
def spectrum(tab):
    A,b=tab;c=[sum(row) for row in A]
    v1=variance([(x,F(1)) for x in b])
    v2=variance(list(zip(b,c))+[(A[i][j],b[i]) for i in range(len(b)) for j in range(i)])
    assert min(v1,v2)>=0
    return v1,v2
pairs={
'paired dyadic':old.method([[],[1],[F(1,4),F(1,4)]],[F(1,4),F(1,4),F(1,2)]),
'paired nondyadic':old.method([[],[F(1,3)],[F(1,12),F(3,4)]],[F(1,4),F(1,4),F(1,2)])}
def main():
    B=Path(__file__).parent
    baseline=json.loads((B/'quant-period-results.json').read_text())
    out={}
    for m,t in list(methods.items())+list(pairs.items()):
        try:
            v1,v2=spectrum(t)
            if m in baseline:assert v1==F(baseline[m]['meanSquare']),(m,v1,baseline[m])
        except OverflowError:
            assert m in baseline
            v1,v2=F(baseline[m]['meanSquare']),None
        for cache in (residue_seq,sums,covariance):cache.cache_clear()
        out[m]={'order1MeanSquare':str(v1),'order2MeanSquare':str(v2) if v2 is not None else None,'order1RMS':math.sqrt(float(v1)),'order2RMS':math.sqrt(float(v2)) if v2 is not None else None}
        print(m,out[m],flush=True)
    assert out['paired dyadic']['order2MeanSquare']=='0'
    assert out['paired nondyadic']['order2MeanSquare']=='1/256'
    (B/'quant-leakage-results.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':main()
