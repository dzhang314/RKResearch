"""Signed chain spectrum and linear endpoint-error replay on held-out cascades."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json, mpmath as mp

B=Path(__file__).resolve().parent
mp.mp.dps=85
def rat(s):
    return Q(str(s).lower().replace('d','e'))
def high(q):
    return mp.mpf(q.numerator)/q.denominator
def chain(m):
    """R_j=b^T A^{j-1} 1 for j>=1; exact source decimal rationals."""
    A=[[rat(x) for x in row] for row in m['A']]
    b=[rat(x) for x in m['b']]
    v=[Q(1)]*len(b)
    R=[Q(1)]
    for j in range(len(b)):
        R.append(sum(x*y for x,y in zip(b,v)))
        v=[sum(x*y for x,y in zip(row,v)) for row in A]
    assert not any(v)
    return R

def log_defects(R,k):
    # z R'(z) = R(z) z (log R)'(z), coefficient recurrence.
    R=R+[Q(0)]*(k+1-len(R))
    l=[Q(0)]
    for j in range(1,k+1):
        l.append(R[j]-sum((i*l[i]*R[j-i] for i in range(1,j)),Q(0))/j)
    l[1]-=1
    return l

def action(v):
    return [-2*v[0]]+[2*(a-b) for a,b in zip(v[:-2],v[1:-1])]+[2*v[-2]]

def truth(n,T):
    v=[mp.exp(-2*T)]
    for j in range(1,n-1):
        v.append(v[-1]*2*T/j)
    return v+[1-sum(v)]

def norm(v):
    return mp.sqrt(sum(x*x for x in v)/len(v))

def forecast(l,n,N,T,grades):
    """First variation of exp(N log R(hL)) using selected signed grades."""
    h=T/N
    v=truth(n,T)
    err=[mp.mpf(0)]*n
    for k in range(1,max(grades)+1):
        v=action(v)
        if k in grades:
            err=[x+N*high(l[k])*h**k*y for x,y in zip(err,v)]
    return norm(err)

def main():
    methods=json.loads((B/'methods.json').read_text())
    models=[x for x in json.loads((B/'applications.json').read_text()) if x['model']=='cascade']
    K=36
    spectra={m['name']:log_defects(chain(m),K) for m in methods}
    out=dict(spectrum={},rows=[])
    for m in methods:
        R=chain(m); l=spectra[m['name']]
        out['spectrum'][m['name']]=[
            dict(grade=k,relative=float(factorial(k)*((R[k] if k<len(R) else 0)-Q(1,factorial(k)))),
                 log_defect=float(l[k])) for k in range(11,18)]
    for model in models:
        n=int(model['key'].split('=')[-1])
        for row in model['rows']:
            T=mp.mpf(str(model['T']))
            l=spectra[row['name']];N=row['N']
            preds={f'11-{k}':float(forecast(l,n,N,T,set(range(11,k+1)))) for k in (11,12,13,14,17,K)}
            ref=row['high'];ratio=preds[f'11-{K}']/ref
            assert abs(ratio-1)<1e-8,(model['key'],row['name'],row['mode'],ratio)
            out['rows'].append(dict(model=model['key'],method=row['name'],work=row['mode'],N=N,actual=ref,predictions=preds))
    (B/'chain-spectrum.json').write_text(json.dumps(out,indent=2)+'\n')
    for name,s in out['spectrum'].items():
        print(name,[(x['grade'],x['relative']) for x in s[:3]])
    for row in out['rows']:
        if row['model'].endswith('=12'):
            print(row['method'],row['work'],[round(v/row['actual'],6) for v in row['predictions'].values()])
if __name__=='__main__':
    main()
