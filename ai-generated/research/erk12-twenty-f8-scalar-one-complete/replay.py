"""Exact factor, Hensel and contact checks after the polynomial norm."""
from pathlib import Path
from gzip import open as gzopen
from importlib.util import spec_from_file_location,module_from_spec
from math import prod
from flint import fmpz,fmpz_poly,nmod_poly,fmpz_mpoly_ctx
import sympy as S

HERE=Path(__file__).resolve().parent
# The independent exact treatment of all characteristic-zero norm poles.
SRC=HERE.parent/'erk12-twenty-f8-scalar-one-boundary'/'verify.py'
spec=spec_from_file_location('boundary',SRC)
source=module_from_spec(spec)
spec.loader.exec_module(source)
QQ,P,l,t,G=source.QQ,source.P,source.l,source.t,source.G

def read_factors():
    with gzopen(HERE/'regular_factors.txt.gz','rt',encoding='ascii') as f:
        out=[fmpz_poly([fmpz(s)for s in ln.split()]) for ln in f]
    assert tuple(p.degree() for p in out)==(528,96,16,16,2,4,4)
    assert all(p.content()==1 and p.leading_coefficient()>0 for p in out)
    return out

def integer_factors():
    f0,f1,f2=source.raw_candidates()
    def evaluate(q):
        h=S.Poly(q,l,domain=S.QQ).clear_denoms()[1].primitive()[1]
        if h.LC()<0:h=-h
        return fmpz_poly([int(v)for v in reversed(h.all_coeffs())])
    fs1={h.degree():h for h,m in S.factor_list(S.Poly(f1,l))[1]}
    fs2={h.degree():h for h,m in S.factor_list(S.Poly(f2,l))[1]
         if not S.Poly(l*(l-1)*G(l),l).rem(h).is_zero}
    q=[l,l-1,2*l-1,S.cancel(G(l)/(2*l-1)),f0,fs1[16],30*l-7,fs2[5],fs2[42]]
    a=[evaluate(b) for b in q]
    assert evaluate(fs2[1])==a[6]
    assert tuple(p.degree()for p in a)==(1,1,1,4,5,16,1,5,42)
    return a

def reduce_poly(a,p):
    return nmod_poly([int(v%p)for v in a.coeffs()],p)

def irreducible(a,primes):
    d=a.degree()
    assert a.content()==1
    mask=(1<<d)-2 # possible degrees 1 to d-1
    for p in primes:
        assert bool(S.isprime(p))
        f=reduce_poly(a,p)
        assert f.degree()==d
        c,r=f.factor()
        assert f==prod((g**m for g,m in r),start=nmod_poly([int(c)],p))
        q=1
        for g,m in r:
            for _ in range(m):q |= q << g.degree()
        mask &= q
    assert mask==0

def resultants():
    y=S.symbols('y')
    R=fmpz_mpoly_ctx.get(('l','t','y'))
    def nt(f):
        W=S.Poly(f,l,t,y,domain=S.QQ).clear_denoms()[1].primitive()[1]
        return R.from_dict({k:int(v)for k,v in W.terms()})
    def vt(f):
        co=f.to_dict()
        assert all(k==0 for i,j,k in co)
        d,e,_=f.degrees()
        return [P([QQ(co.get((i,j,0),0))for i in range(d+1)])for j in range(e+1)]
    N=nt(source.n(y))
    disc=N.resultant(N.derivative('y'),'y')
    F=nt(source.F)
    gates=[(nm,nt(v)) for nm,v in [
        ('t',t),('t-1',t-1),('t-l',t-l),('G(t)',G(t)),('d',source.Ds),
        ('N0',source.n(S.Integer(0))),('N1',source.n(S.Integer(1)))
    ]]+[('disc',disc)]
    res=[vt(F.resultant(g,'t')) for _,g in gates]
    assert all(len(x)==1 for x in res)
    assert tuple(x[0].degree() for x in res)==(4,4,9,25,36,44,44,486)
    return [(nm,vt(g),r[0])for (nm,g),r in zip(gates,res)]

def main():
    fs=read_factors()
    guards=integer_factors()
    for a in fs:assert all(a.gcd(g).degree()==0 for g in guards)
    for i,a in enumerate(fs):assert all(a.gcd(b).degree()==0 for b in fs[:i])
    gates=resultants()
    irrs=((13,19,23,29),(13,17,19,29),(13,17,53),(13,17,19),
          (13,),(17,23),(13,19))
    certificate=(
        (43,31,(),((1,1),(1,2),(2,3)),2),
        (37,32,(('disc',6),),((1,4),(2,3)),0),
        (17,15,(('N0',16),),((3,3),),0),
        (31,21,(('N1',17),),((3,2),),0),
        None,
        (19,7,(('t-1',1),('N1',1)),((3,2),),0),
        (43,39,(('G(t)',2),),((1,2),(2,3)),0),
    )
    for a,ip,entry in zip(fs,irrs,certificate):
        irreducible(a,ip)
        degree=a.degree()
        if entry is None:
            assert a==fmpz_poly([10,-15,6])
            assert a[1]**2-4*a[0]*a[2]==-15
            print("label 2 has no real root")
            continue
        p,x,removed,blocks,zeros=entry
        assert bool(S.isprime(p))
        fp=reduce_poly(a,p)
        assert fp.degree()==degree and fp(x)==0 and fp.derivative()(x)!=0
        Fp=nmod_poly([source.ev0(b,x,p)for b in source.FC],p)
        assert Fp.degree()==4 and Fp.gcd(Fp.derivative()).degree()==0
        J=P(a.coeffs())
        cp=nmod_poly([1],p); seen=[]
        for nm,v,r in gates:
            if not (r%J).is_zero():continue
            g=Fp.gcd(nmod_poly([source.ev0(b,x,p)for b in v],p))
            assert g.degree()==1 and g[1]==1
            seen.append((nm,int(-g[0])%p))
            cp=(cp*g)//cp.gcd(g)
        assert tuple(seen)==removed
        fp,rem=divmod(Fp,cp)
        assert rem.is_zero()
        out,n=source.test(p,x,[int(v)for v in fp.coeffs()])
        assert tuple(sorted(out))==tuple(sorted(blocks)) and n==zeros
        print("label",degree,"place",(p,x),"t-degree",fp.degree(),
              "forbidden",removed,"blocks",out,"late zeros killed",zeros)
    print("PASS: every regular scalar-one label factor and true contact")

if __name__=='__main__':
    main()
