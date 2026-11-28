"""Complete finite localization and exact d2=0 exclusion."""
from silent_eighth_model import silent8, fmpq_poly, monicq, small_exact_guard, reduce_coef
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import reduce

P=1009


def coefficients(A):
    t=A.to_dict()
    return [fmpq_poly([t.get((0,i,j),0) for j in range(A.degrees()[2]+1)])
            for i in range(A.degrees()[1]+1)]


def rpoly(A,g,B,W):
    a=[B(0)]*(A.degrees()[1]+1)
    for (i,j,k),v in A.to_dict().items():
        assert i==0
        a[j]+=reduce_coef(v,P)*g**k
    return W(a)


def check():
    K,A,_,gs=silent8()
    v=coefficients(K)
    assert reduce(lambda a,b:a.gcd(b),v)==1
    x=nmod_poly([reduce_coef(t(1),P) for t in v],P)
    y=nmod_poly([reduce_coef(t(1),P) for t in coefficients(A[0])],P)
    assert x.degree()==15 and y.degree()==37 and x.gcd(y)==1
    print("finite gamma/r localization: full 15/37 at gamma=1 mod1009, no new global exclusion",
          flush=True)

    D2=monicq(fmpq_poly([1,-20,180,-840,1680]))
    parents=[K,*A]
    assert sorted((p.degree(),e) for p,e in D2.factor()[1])==[(4,1)]
    assert [max(i for i,z in enumerate(coefficients(a)) if z%D2) for a in parents]==[15,37,40]
    assert small_exact_guard(parents,gs[2],D2)==3
    F=nmod_poly([reduce_coef(c,P) for c in D2.coeffs()],P)
    fact=F.factor()[1]
    assert sorted((f.degree(),e) for f,e in fact)==[(1,1),(3,1)]
    G=nmod_poly([1],P)
    for f,e in fact:G*=f**e
    assert G==F
    for factor,e in fact:
        B=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)(
            [int(x) for x in factor.coeffs()]),var="g")
        W=fq_default_poly_ctx(B)
        rows=[rpoly(a,B.gen(),B,W) for a in parents]
        assert [a.degree() for a in rows]==[15,37,40]
        D=reduce(lambda a,b:a.gcd(b),rows)
        assert D.degree()==3
    print("d2=0: entire exact cubic alpha guard, full relative r degrees preserved in both residues",
          flush=True)


if __name__=="__main__":
    check()
