"""FLINT 3.6 exact real-only root isolation for the standard 64-bit wheel.

Pure Python-FLINT fallback is all-complex root isolation.
"""
from pathlib import Path
from ctypes import CDLL, POINTER, Structure, c_long,c_ulong,c_int,c_char_p,c_void_p,sizeof,byref,string_at
from functools import lru_cache
from flint import arb,ctx
import flint

class Poly(Structure):
    _fields_=[('coeffs',c_void_p),('alloc',c_long),('length',c_long)]
class Arf(Structure):
    _fields_=[('exponent',c_long),('size',c_long),('limbs',(c_ulong*2))]
class Mag(Structure):
    _fields_=[('exponent',c_long),('mantissa',c_ulong)]
class Arb(Structure):
    _fields_=[('midpoint',Arf),('radius',Mag)]

@lru_cache(None)
def lib():
    assert flint.__FLINT_VERSION__=='3.6.0' and sizeof(c_long)==8 and sizeof(Arb)==48
    p=next((Path(flint.__file__).resolve().parents[1]/'python_flint.libs').glob('libflint-*.so.*'))
    l=CDLL(str(p))
    P=POINTER(Poly); F=POINTER(c_long)
    for n,r,s in [('fmpz_poly_init',None,[P]),('fmpz_poly_clear',None,[P]),
      ('fmpz_poly_set_str',c_int,[P,c_char_p]),('fmpz_clear',None,[F]),
      ('_arb_vec_init',c_void_p,[c_long]),('_arb_vec_clear',None,[c_void_p,c_long]),
      ('arb_fmpz_poly_real_roots',c_long,[c_void_p,P,c_int,c_long]),
      ('arb_get_interval_fmpz_2exp',None,[F,F,F,c_void_p]),
      ('fmpz_get_str',c_void_p,[c_void_p,c_int,F]),('flint_free',None,[c_void_p])]:
        f=getattr(l,n);f.restype=r;f.argtypes=s
    return l

def _run(p):
    l=lib();q=Poly();l.fmpz_poly_init(byref(q))
    N=p.degree()
    assert N>0
    b=l._arb_vec_init(N)
    a=c_long();c=c_long();e=c_long()
    def read(z):
        p=l.fmpz_get_str(None,10,byref(z))
        try:return int(string_at(p))
        finally:l.flint_free(p)
    try:
        assert l.fmpz_poly_set_str(byref(q),(str(N+1)+'  '+' '.join(str(z) for z in p)).encode())==0
        nr=l.arb_fmpz_poly_real_roots(b,byref(q),0,ctx.prec)
        assert 0<=nr<=N
        out=[]
        for i in range(nr):
            l.arb_get_interval_fmpz_2exp(byref(a),byref(c),byref(e),b+i*sizeof(Arb))
            a0,a1,k=read(a),read(c),read(e)
            assert a0<=a1
            out.append((arb(a0)*arb(2)**k).union(arb(a1)*arb(2)**k))
        assert all(x<y for x,y in zip(out,out[1:]))
        return out
    finally:
        for z in (a,c,e):l.fmpz_clear(byref(z))
        l._arb_vec_clear(b,N);l.fmpz_poly_clear(byref(q))

def roots(p):
    try:
        return _run(p)
    except (AssertionError, AttributeError, OSError, StopIteration):
        rr=p.complex_roots()
        assert len(rr)==p.degree() and all(m==1 and (x.imag.is_zero() or not x.imag.contains(0)) for x,m in rr)
        return sorted((x.real for x,m in rr if x.imag.is_zero()),key=lambda a:a.mid())
