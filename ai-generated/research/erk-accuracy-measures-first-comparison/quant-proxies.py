"""Exploratory numerical proxies for the coefficient quantization direction."""
from holdout import *
import json,math
from fractions import Fraction as F
B=Path(__file__).resolve().parent
s=json.loads((B/'refined-scores.json').read_text())
def dyadic(x):return x.denominator&(x.denominator-1)==0
def rounded(tab,bits):
    A,b=tab
    with gp.context(precision=bits):
        def conv(x):
            q=gp.mpq(sw.cast(x))
            return F(int(q.numerator),int(q.denominator))
        return tuple(tuple(conv(v) for v in row) for row in A),tuple(conv(v) for v in b)
def norm_exact(q):return abs(float(q))
for m,tab in methods.items():
    A,b=tab;p=order(m)
    res=[];resall=[];coef=[];resfirst=[]
    for q in range(13,66):
        if q in (24,53):continue
        R=rounded(tab,q);w=weights(R)
        rs=[float(abs(fac(t)*w(t)-1)*2**q) for n in range(1,p+1) for t in trees(n)]
        res.append(rs[0]);resall.append(max(rs));coef.append(float(sum(abs(a-b) for a,b in zip(R[1],b))*2**q))
        resfirst.append(float(abs(sum(R[1])-1)*2**q))
    s[m].update(nondyadicB=float(sum(abs(v) for v in b if not dyadic(v))),nondyadicA=float(max(sum(abs(v) for v in row if not dyadic(v)) for row in A)),quantConsistencyRMS=float(np.sqrt(np.mean(np.array(res)**2))),quantConsistencyMax=max(res),quantOrderRMS=float(np.sqrt(np.mean(np.array(resall)**2))),quantOrderMax=max(resall),quantWeightRMS=float(np.sqrt(np.mean(np.array(coef)**2))))
(B/'quant-proxies.json').write_text(json.dumps(s,indent=2))
