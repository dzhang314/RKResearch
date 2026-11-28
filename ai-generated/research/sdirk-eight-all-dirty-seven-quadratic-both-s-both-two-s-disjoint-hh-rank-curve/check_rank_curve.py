"""Exact finite projections and rank-guard fibres for the shared curve."""
from projective_lines import *
from sympy import isprime
from flint import nmod_poly

sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from places import spec,stable_common
from field_fmpq import Field

def remap(q):
    return CZ.from_dict(q.to_dict())
def endpoint():
    rows,(P1,P2,D3,D4),F,G,C,Cs,guards=bivar_factor()
    raw,LL=forms(rows,F)
    pure=[Hs,Hs+2]
    test=[strip(F.resultant(v,'s'),pure) for v in (P1,P2)]
    assert [x.degrees() for x in test]==[(952,0,0),(1019,0,0)]
    assert test[0].gcd(test[1]).is_constant() and all(test)
    print('rank-root chart: exact H projections have unit gcd',flush=True)
    cc=[coeff(l,k) for l in LL for k in (0,1)]
    base=[F,*cc]
    pure=[Hs,Hs+2]
    out=[strip(F.resultant(v,'s'),pure) for v in cc]
    assert [u.total_degree() for u in out]==[73,66,112,105,85,78]
    G=out[0]
    for t in out[1:]:G=G.gcd(t)
    ((f,e),)=G.factor()[1]
    assert f.degrees()==(18,0,0) and e==2
    K=Field(remap(f));t=monotonic()
    bb=K.joint([K.trans(remap(x)) for x in base])
    print('no-line exact s gcd',len(bb)-1,'seconds',monotonic()-t,flush=True)
    assert len(bb)==2
    s0=-bb[0]
    ev=lambda x:K.trans(remap(x),var=2,values=(1,s0))
    Z=[ev(x) for x in rows]
    zR=ev(raw[2])
    TG=K.gcd(Z[0],zR)
    assert len(TG)==3
    print('exact guard gcd',len(TG)-1,flush=True)
    for i,g in enumerate(Z[1:]):
        assert not K.divrem(g,TG)[1]
    p,h=1009,322
    Hp=spec(f,p,1,var=0)
    assert isprime(p) and Hp.degree()==18 and not Hp(h) and Hp.derivative()(h)
    def eval_poly(v):
        return int(nmod_poly([int(x.numerator)%p*pow(int(x.denominator)%p,-1,p)%p for x in v.coeffs()],p)(h))
    ss=eval_poly(s0)
    pp=[nmod_poly([eval_poly(q) for q in a],p) for a in Z]
    G=stable_common(pp,[len(r)-1 for r in Z])
    assert ss==775 and G is not None and G.degree()==2
    print('all rank lines lost: exact guard degree 2 exhausts the stable joint z-gcd',flush=True)
if __name__=='__main__':endpoint()
