#!/usr/bin/env python3
"""Exact finite A/A obstruction with cubic-pure physical stage three."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
file=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-one-zero-tap'/'check-one-zero.py'
spec=spec_from_file_location('onez',file); onez=module_from_spec(spec);sys.modules[spec.name]=onez;spec.loader.exec_module(onez)
from onez import *

hh=4*u**3-12*u**2+3*u+2
uq=s.CRootOf(hh,0)
F=s.QQ.algebraic_field(uq)
@lru_cache(None)
def pure_data():
    q,p=ca('A','A')
    a,b=[s.Poly(g.subs(u,uq),v,domain=F.poly_ring(z)) for g in (q,p)]
    R=s.Poly(a.resultant(b),z,domain=F)
    assert R.degree()==78
    g0=s.Poly(z**24,z,domain=F)
    fs=[]
    for vi,m in [(2,1),(1,2),(0,3)]:
        q1=s.Poly(q.subs(u,uq).subs(v,vi),z,domain=F)
        hz=min(i[0] for i,c in q1.terms())
        f=q1.exquo(s.Poly(z**hz,z,domain=F)).monic()
        assert f.degree()==4
        assert s.Poly(p.subs(u,uq).subs(v,vi),z,domain=F).rem(f).is_zero
        g0*=f**m
        fs.append((vi,f))
    f=R.exquo(g0).monic()
    assert f.degree()==30
    fs.append((None,f))
    ret=[]
    for vi,f in fs:
        def red(g):
            h=sum(s.Poly(c,z,domain=F).rem(f).as_expr()*v**i[0] for i,c in g.terms())
            return s.expand(h.subs(uq,u))
        f1,f2=red(a),red(b)
        assert f1!=0
        ff=s.expand(f.as_expr().subs(uq,u))
        ret.append((vi,ff,f1,f2))
    return ret

def pure_gate(E,U,Z,V,explicit):
    T,L,M=[eval_scalar(E,Q,{z:Z,v:V,u:U}) for Q in center_models('A','A')]
    if T==E.zero:return 'T zero'
    a,b=[E.mul(E.mul(Z,q),E.inv(T)) for q in (L,M)]
    x8=E.sub(Z,E.one)
    x=[E.one,E.add(E.one,U),E.add(E.one,E.mul(E.const(2),U)),a,b,
       E.sub(x8,E.mul(E.const(2),V)),E.sub(x8,V),x8]
    A=Ops(E)
    kv=eval_scalar(E,kap(u),{u:U})
    if kv==E.zero:return 'bad front kap v'
    if explicit is not None:
        if explicit==0:return 'v0'
        peer=7 if explicit==2 else 6
        assert x[4]==x[peer]
        nodes=x[:4]+x[5:]
        if len(set(nodes))!=7:return ('extra repeat',len(set(nodes)))
        W=[A.integrate(A.prodnodes([y for y in nodes if y!=t]),Z) for t in x[:3]]
        val=E.sub(E.mul(E.sub(x[2],x[1]),W[0]),E.mul(E.sub(x[2],x[0]),E.mul(W[1],kv)))
        return 'affine pass' if val!=E.zero else 'affine zero'
    if len(set(x))!=8:return ('repeat',len(set(x)))
    rear=rear_data(E,Z,V,[x[0]]+x[3:])
    if isinstance(rear,str):return rear
    seed,ell,G=rear
    W=[A.integrate(A.prodnodes(x[:i]+x[i+1:]),Z) for i in range(8)]
    pR0,pR1=[],[]
    for l,g,w in zip(A.lagrange(x[-3:]),seed,W[-3:]):
        pR0=A.add(pR0,A.scale(l,E.mul(g,w)))
        pR1=A.add(pR1,A.scale(l,g))
    L0,L1=A.eval(pR0,x[2]),A.eval(pR1,x[2])
    M0=E.add(E.mul(ell,A.eval(pR0,b)),E.mul(G,W[4]))
    M1=E.add(E.mul(ell,A.eval(pR1,b)),G)
    C=E.sub(E.mul(L0,M1),E.mul(L1,M0))
    return 'det pass' if C!=E.zero else 'det zero'

def probe_pure(rec,p):
    vi,f,F1,F2=rec
    Uvalues=[x for x in range(p) if (4*x**3-12*x*x+3*x+2)%p==0]
    assert len(Uvalues)==3
    D=s.degree(f,z)
    report=[]
    for U0 in Uvalues:
        fp=remu(f,U0,p)
        if fp.degree()!=D:return 'z shrink'
        lead, facs=fp.factor_list()
        found=s.Poly(lead,z,modulus=p)
        for fac,m in facs:found*=fac**m
        assert found==fp
        for fac,m in facs:
            E=Ext(p,[int(x) for x in fac.all_coeffs()[::-1]])
            U,Z=E.const(U0),E.root()
            assert E.power(Z,p**E.n)==Z
            for ell in s.factorint(E.n):
                hx=E.sub(E.power(Z,p**(E.n//ell)),Z)
                assert hx!=E.zero and E.mul(hx,E.inv(hx))==E.one
            if Z==E.zero:return 'z0'
            A,B=[coeffAt(P,v,{z:Z,u:U},E) for P in (F1,F2)]
            if A[-1]==E.zero:return 'v shrink'
            G=E.gcd(A,B)
            if len(G)!=2:return ('v not linear',E.n,len(G)-1)
            V=E.sub(E.zero,G[0])
            if vi is not None and V!=E.const(vi):return 'wrong fixed v'
            val=pure_gate(E,U,Z,V,vi)
            if val not in ('v0','affine pass','det pass'):return val
            report.append((U0,E.n,val))
    return 'OK',report

TESTS = {
    2:(149,[(31,1,'affine pass'),(31,3,'affine pass'),(52,2,'affine pass'),
            (52,2,'affine pass'),(69,4,'affine pass')]),
    1:(149,[(31,2,'affine pass'),(31,2,'affine pass'),(52,1,'affine pass'),
            (52,3,'affine pass'),(69,1,'affine pass'),(69,1,'affine pass'),
            (69,2,'affine pass')]),
    0:(43,[(20,1,'v0'),(20,3,'v0'),(34,1,'v0'),(34,1,'v0'),
           (34,2,'v0'),(35,1,'v0'),(35,3,'v0')]),
    None:(149,[(31,4,'det pass'),(31,5,'det pass'),(31,21,'det pass'),
              (52,1,'det pass'),(52,1,'det pass'),(52,3,'det pass'),
              (52,25,'det pass'),(69,1,'det pass'),(69,3,'det pass'),
              (69,4,'det pass'),(69,21,'det pass')]),
}

if __name__=='__main__':
    import warnings,time,resource
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
    tic=time.monotonic()
    assert s.Poly(hh,u,modulus=19).is_irreducible
    re=pure_data()
    assert [(v0,s.degree(f,z)) for v0,f,q,p in re]==[(2,4),(1,4),(0,4),(None,30)]
    print('projection exact:',[(v0,s.degree(f,z)) for v0,f,q,p in re],flush=True)
    for rec in re:
        v0=rec[0];p,rr=TESTS[v0]
        assert s.isprime(p)
        a=probe_pure(rec,p)
        assert a==('OK',rr),(v0,p,a)
        print(f'{v0=} p{p}: all fixed (u, z-field, obstruction) cases {rr}',flush=True)
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
