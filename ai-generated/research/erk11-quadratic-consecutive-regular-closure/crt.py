"""Exact integer bivariate resultant by bounded CRT (Linux multiprocessing)."""
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from math import gcd,lcm
from flint import nmod_mpoly_ctx,fmpq_poly
from sympy import prevprime

def primitive_dict(p):
    d=p.to_dict()
    scale=lcm(*(int(a.denominator) for a in d.values()))
    z={k:int(a.numerator)*(scale//int(a.denominator)) for k,a in d.items()}
    g=gcd(*z.values())
    return {k:a//g for k,a in z.items()}

def _work(p):
    C=nmod_mpoly_ctx.get(("r","y"),modulus=p)
    a=C.from_dict({k:v%p for k,v in _A.items()})
    b=C.from_dict({k:v%p for k,v in _B.items()})
    if a.degrees()[1-_axis]!=_m or b.degrees()[1-_axis]!=_n:
        return None
    cv=a.resultant(b,1-_axis)
    z=[0]*(_deg+1)
    for k,v in cv.to_dict().items():
        assert k[1-_axis]==0 and k[_axis]<=_deg
        z[k[_axis]]=int(v)
    return p,z

def resultant(a,b,axis,workers=3):
    global _A,_B,_axis,_m,_n,_deg
    _A,_B=primitive_dict(a),primitive_dict(b)
    _axis=axis
    _m=max(k[1-axis] for k in _A)
    _n=max(k[1-axis] for k in _B)
    _deg=_n*max(k[axis] for k in _A)+_m*max(k[axis] for k in _B)
    # Bound for every integer coefficient, summing row entry l1 norms in
    # the padded Sylvester determinant; see the proof's CRT section.
    height=sum(abs(a) for a in _A.values())**_n*sum(abs(b) for b in _B.values())**_m
    primes=[]
    p=2**61
    for _ in range((height.bit_length()+10)//60+10):
        p=int(prevprime(p))
        primes.append(p)
    z=[0]*(_deg+1)
    N=1
    count=0
    with ProcessPoolExecutor(max_workers=workers,mp_context=get_context("fork")) as pool:
        for row in pool.map(_work,primes,chunksize=1):
            if row is None:
                continue
            p,data=row
            ni=pow(N%p,-1,p)
            for j in range(_deg+1):
                z[j]+=N*(((data[j]-z[j])%p)*ni%p)
            N*=p
            count+=1
            if N>2*height:
                break
    assert N>2*height
    vals=[a if 2*a<=N else a-N for a in z]
    assert max(map(abs,vals))<=height
    out=fmpq_poly(vals)
    print(f"Exact CRT axis {axis}: degree {out.degree()}, coefficient height bound "
          f"{height.bit_length()} bits, {count} degree-preserving 61-bit primes.",flush=True)
    return out

def _point(z):
    from flint import fmpz_poly
    a=fmpz_poly([p(z) for p in _AX])
    b=fmpz_poly([p(z) for p in _BX])
    if a.degree()!=len(_AX)-1 or b.degree()!=len(_BX)-1:
        return None
    return a.resultant(b)==_archive(z)

def verify_evaluations(a,b,axis,receipt,workers=3):
    """Independent deterministic verification of any supplied exact archive."""
    from flint import fmpz_poly
    global _AX,_BX,_archive
    A,B=primitive_dict(a),primitive_dict(b)
    da=max(k[axis] for k in A); db=max(k[axis] for k in B)
    m=max(k[1-axis] for k in A); n=max(k[1-axis] for k in B)
    bound=n*da+m*db
    assert receipt.degree()<=bound
    assert all(int(c.denominator)==1 for c in receipt)
    def sections(p,d,k):
        return [fmpz_poly([p.get((i,j) if axis==0 else (j,i),0)
                           for i in range(d+1)]) for j in range(k+1)]
    _AX=sections(A,da,m)
    _BX=sections(B,db,n)
    _archive=fmpz_poly([int(c.numerator) for c in receipt])
    samples=[0]
    for j in range(1,(bound+da+db+4)//2+1):
        samples.extend((j,-j))
    count=0
    with ProcessPoolExecutor(max_workers=workers,mp_context=get_context("fork")) as pool:
        for v in pool.map(_point,samples,chunksize=8):
            if v is None:
                continue
            assert v
            count+=1
            if count>bound:
                break
    assert count==bound+1
    print(f"Exact archived axis {axis} verified at {count} distinct integer points "
          f"(degree bound {bound}); no specialization degree-drop accepted.",flush=True)
