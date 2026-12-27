"""Exact binary RNE arithmetic for the safe extrapolation realization."""
from fractions import Fraction as F
from pathlib import Path
import importlib.util,json,mpmath as mp
from math import factorial
B=Path(__file__).parent
spec=importlib.util.spec_from_file_location('coverage',B/'dissipative-coverage.py')
cov=importlib.util.module_from_spec(spec);spec.loader.exec_module(cov)
mp.mp.dps=100

def rne(x,q):
    x=F(x)
    if not x:return x
    sign=-1 if x<0 else 1
    a,b=abs(x.numerator),x.denominator
    e=a.bit_length()-b.bit_length()
    if (a < b<<e if e>=0 else a<<(-e)<b):e-=1
    k=e-q+1
    if k>=0:b<<=k
    else:a<<=-k
    v,r=divmod(a,b)
    if 2*r>b or (2*r==b and v%2):v+=1
    return F(sign*(v<<k)) if k>=0 else F(sign*v,1<<(-k))

def output(w,b,z,q=None,rounded=False):
    # Direct serial Butcher arithmetic, fixed order of each dot product.
    R=(lambda u:rne(u,q)) if rounded else F
    aout=F(0);bout=F(0)
    for n,(wn,bn) in enumerate(zip(w,b),1):
        a=F(1,n);p=wn/n;v=bn/n
        if q is not None:a,p,v=map(lambda x:rne(x,q),(a,p,v))
        total=F(0)
        for j in range(n):
            Y=R(1+total);K=R(z*Y)
            aout=R(aout+R(p*K));bout=R(bout+R(v*K))
            total=R(total+R(a*K))
    return R(1+aout),R(1+bout)

def high(v):
    return mp.mpf(v.numerator)/v.denominator

def main():
    assert rne(F(17,16),4)==1 and rne(F(19,16),4)==F(5,4)
    rows=[]
    for m in (4,8,12,16,20):
        w,b=cov.realize(m,F(2*m),F(1))
        for z in map(F,('-1/4','-1','-2','-4')):
            ex=mp.exp(high(z))
            lo=sum(z**j/factorial(j) for j in range(160))
            hi=lo+z**160/factorial(160)
            def magnitude_bounds(y):
                return max(F(0),lo-y,y-hi),max(abs(y-lo),abs(y-hi))
            P,L=output(w,b,z)
            true=abs(high(P)-ex);est=abs(high(P-L))
            assert magnitude_bounds(P)[1]<=abs(P-L)
            for q in (11,24,53,113):
                Ps,Ls=output(w,b,z,q)
                Pq,Lq=output(w,b,z,q,True)
                rounded_err=abs(high(Pq)-ex);rounded_est=abs(high(Pq-Lq))
                errlo,errhi=magnitude_bounds(Pq)
                assert errlo>abs(Pq-Lq) or errhi<=abs(Pq-Lq)
                rows.append(dict(m=m,z=str(z),q=q,exact_error=float(true),exact_estimate=float(est),
                    primary_storage=float(abs(high(Ps-P))),
                    primary_arithmetic=float(abs(high(Pq-Ps))),
                    total_error=float(rounded_err),computed_estimate=float(rounded_est),
                    false_bound=bool(errlo>abs(Pq-Lq)),zero_signal=(Pq==Lq)))
    (B/'extrapolation-rounding.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    for q in (11,24,53,113):
        z=[r for r in rows if r['q']==q]
        print(q,'failures',sum(r['false_bound'] for r in z),'zero',sum(r['zero_signal'] for r in z),
              'maxerror',max(r['total_error'] for r in z))
    for m in (4,8,12,16,20):
        print(m,[(r['q'],r['total_error'],r['computed_estimate']) for r in rows if r['m']==m and r['z']=='-1/4'])
if __name__=='__main__':
    main()
