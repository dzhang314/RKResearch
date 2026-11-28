"""Exact silent-eighth closure: both signed cuts, all protected factors."""
from silent_eighth_model import (silent8,head_reduced,monicq,small_exact_guard,reduce_coef)
from integer_resultant import interpolate
from flint import (fmpq_poly,nmod_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,
                   fq_default_ctx,fq_default_poly_ctx)
from functools import reduce
from collections import Counter
import sys

P=1009
C0_GUARD=2
GUARDS={(3,2):(2,1),(12,2):(2,1),(12,6):(2,1),(4,12):(2,3),
        (42,2):(7,1),(30,4):(1,1)}


def univ(R):
    a=R.to_dict()
    assert R.degrees()[:2]==(0,0)
    return fmpq_poly([a.get((0,0,j),0) for j in range(R.degrees()[2]+1)])


def mod_poly(f):
    u=nmod_poly([reduce_coef(a,P) for a in f.coeffs()],P)
    assert u.degree()==f.degree() and u.leading_coefficient()==1
    return u


def aux(K,T):
    C=nmod_mpoly_ctx.get(("q","r","gamma"),P)
    cv=lambda f:C.from_dict({m:reduce_coef(x,P) for m,x in f.to_dict().items()})
    W,X=map(cv,(K,T))
    assert W.degrees()==K.degrees() and X.degrees()==T.degrees()
    R=W.resultant(X,1)
    a=R.to_dict()
    assert R.degrees()[:2]==(0,0)
    return nmod_poly([int(a.get((0,0,i),0)) for i in range(R.degrees()[2]+1)],P)


def diagonal(K,S,direct):
    Z=monicq(fmpq_poly(interpolate(K,S,True)))
    assert Z.degree()==1961
    z=aux(K,S)
    assert mod_poly(Z)==z*pow(int(z.leading_coefficient()),-1,P)
    if direct:
        assert Z==monicq(univ(K.resultant(S,1)))
        print("independent direct exact multivariate resultant matches",flush=True)
    fac=[(monicq(f),n) for f,n in Z.factor()[1]]
    assert sorted((f.degree(),e) for f,e in fac)==sorted([
        (1,144),(3,1),(572,1),(12,2),(3,2),(42,2),
        (30,2),(30,4),(144,4),(12,6),(4,12),(4,63)])
    pp=fmpq_poly([1])
    for f,e in fac:pp*=f**e
    assert pp==Z
    assert (fmpq_poly([0,1]),144) in fac
    assert (monicq(fmpq_poly([1,-20,180,-840,1400])),63) in fac
    assert (monicq(fmpq_poly([1,-20,180,-840,1680])),12) in fac
    print("exact monic degree1961 and complete factorization checked",flush=True)
    return fac


def degree_after(F,M):
    z=F.to_dict()
    return max(i for i in range(F.degrees()[1]+1)
               if fmpq_poly([z.get((0,i,j),0) for j in range(F.degrees()[2]+1)])%M)


def read_r(R,g,C,W):
    a=[C(0)]*(R.degrees()[1]+1)
    for (i,j,k),v in R.to_dict().items():
        assert i==0
        a[j]+=reduce_coef(v,P)*g**k
    return W(a)


def cases(Z):
    p=Z**0
    fs=Z.factor()[1]
    for f,e in fs:p*=f**e
    assert p==Z
    return fs


def check(direct=False):
    K,S,_,guards=silent8()
    F=[K,*S]
    f0,f1=head_reduced()[3:5]
    now=f0.resultant(f1,1)
    assert now.degrees()==(0,0,306)
    fid=[monicq(f) for f,e in univ(now).factor()[1] if f.degree()==144]
    assert len(fid)==1
    fid=fid[0]
    aux2=aux(K,S[1])
    assert aux2.degree()==2093
    hist=Counter()
    for Q,e in diagonal(K,S[0],direct):
        key=(Q.degree(),e)
        if key in ((1,144),(4,63)):
            continue
        M=mod_poly(Q)
        if key in ((572,1),(30,2)):
            assert M.gcd(aux2)==1
            hist[key]+=1
            continue
        if key in GUARDS:
            guard,lower=GUARDS[key]
            assert small_exact_guard(F,guards[guard],Q)==lower
            nominal=[15,37,40]
        elif key==(3,1):
            nominal=[degree_after(s,Q) for s in F]
            assert nominal==[14,36,38]
            lower=0
        else:
            assert key==(144,4) and Q==fid
            nominal=[15,37,40]
            lower=2
        fs=cases(M)
        if key==(144,4):
            assert sorted((f.degree(),j) for f,j in fs)==[(6,1),(8,1),(130,1)]
        for p,j in fs:
            C=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)(
                [int(x) for x in p.coeffs()]),var="g")
            g=C.gen()
            W=fq_default_poly_ctx(C)
            rd=lambda d:read_r(d,g,C,W)
            R=list(map(rd,F))
            assert [x.degree() for x in R]==nominal
            comm=reduce(lambda a,b:a.gcd(b),R)
            assert comm.degree()==lower
            if key==(144,4):
                a,b=map(rd,(f0,f1))
                assert (a.degree(),b.degree())==(9,9)
                d=a.gcd(b)
                assert d.degree()==1
                r=-d[0]/d[1]
                # All factors canceled in the head and both cleared reads
                # are units at the entire integral f-drop common root.
                assert all(rd(guards[i])(r)!=0 for i in (0,1,2,3,12))
            hist[key]+=1
    assert hist==Counter({(3,1):1,(572,1):1,(12,2):3,(3,2):1,(42,2):5,
                          (30,2):1,(30,4):2,(144,4):3,(12,6):4,(4,12):2})
    print("all actual silent-eighth exact branches excluded",dict(sorted(hist.items())),
          flush=True)


if __name__=="__main__":
    check("--direct" in sys.argv[1:])
