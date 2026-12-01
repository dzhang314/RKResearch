"""Exact small-prime fibre searches for the real scaled-old l,r curve."""
from argparse import ArgumentParser
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly
from functools import reduce
from hashlib import sha256
from itertools import permutations
from math import gcd,lcm
from pathlib import Path
import sympy as S

ap=ArgumentParser()
ap.add_argument("--finite",type=Path,default=Path(__file__).resolve().parents[1]/"erk12-twenty-f8-movable-old-finite/verify.py")
args=ap.parse_args()
src=args.finite
assert sha256(src.read_bytes()).hexdigest()=="c6faaf7ff937721803e82e23904dd66509ef089e75f0706fd655a9f9511a7ffd"
# Read only the exact characteristic-zero entrance resultant part of
# the pinned sibling verifier. No plaintext or numerical input is used.
env={}
cut="m,f=(S.Poly(a,t,domain=S.ZZ[l,r])"
top,tail=src.read_text().split(cut,1)
assert top and tail
exec(compile(top,str(src),"exec"),env)
terms=env["R"].terms()
assert env["rh"]=="062f469fe848d75b1ce31b41fd429513e871786823e5ff4f0e6eb6103ceb850d"

def geom(F,l,r):
    P=fq_default_poly_ctx(F)
    X=P.gen()
    one=F(1)
    l=F(l)
    G=X**5-(one*5/2)*X**4+(one*25/11)*X**3-(one*10/11)*X**2+(one*5/33)*X-one/132
    H=X**4-2*X**3+(one*4/3)*X**2-(one/3)*X+one/42
    assert not l.is_zero() and l!=1 and not r.is_zero() and r!=1 and l!=r
    diff=H(l)*G(r)-H(r)*G(l);assert not diff.is_zero()
    ep=(r-l)*G(l)*G(r)/diff
    zh=l+(r-l)*G(r)*H(l)/diff
    N=(X-zh)*G+ep*H
    assert not N(0).is_zero() and not N(1).is_zero() and N.gcd(N.derivative()).degree()==0
    Q,R=divmod(N,(X-l)*(X-r));assert R.is_zero()
    SS=X*X*(X-r)**2
    def Ig(f):
        return P([F(0)]+[u/(i+1)for i,u in enumerate(f.coeffs())])
    IS=Ig(SS)
    f,R=divmod(G(l)*(IS-SS*(X-l))-G*IS(l),X-l);assert R.is_zero()
    gc=Q.gcd(f)
    assert gc.degree()==1
    t=-gc[0]/gc[1]
    assert not t.is_zero() and t!=1 and t!=l and t!=r
    M,R=divmod(Q,X-t); assert R.is_zero()
    assert M.degree()==3
    return P,X,G,N,M,t,Ig,l,r,IS

def test(p,ls):
    # Reject a residue unless every algebraic r candidate is represented,
    # with unit leading coefficient and all actual required divisors.
    out=[0]*25
    for (i,j),v in terms:out[j]=(out[j]+int(v)*pow(ls,i,p))%p
    if not out[-1]:return ("R_lc",)
    fr=nmod_poly(out,p)
    cc,fs=fr.factor()
    assert fr==reduce(lambda a,b:a*b,(R**m for R,m in fs),nmod_poly([int(cc)],p))
    if not all(m==1 for _,m in fs):return ("R_disc",)
    ans=[]
    for R,m in fs:
        d=R.degree()
        mod=fmpz_mod_poly_ctx(p)([int(x)for x in R.coeffs()])
        F=fq_default_ctx(modulus=mod,var="r")
        a=F.gen()
        try:
            assert fq_default_poly_ctx(F)([int(x)for x in R.coeffs()])(a).is_zero()
            B=geom(F,ls,a)
            _,cs=B[4].factor()
            me=lcm(*(c.degree()for c,_ in cs))
            if me>1:
                F=fq_default_ctx(p,degree=d*me,var="z")
                C=fq_default_poly_ctx(F)([int(x)for x in R.coeffs()])
                rts=C.roots()
                assert len(rts)==d
                a=rts[0][0]
                B=geom(F,ls,a)
            P,X,G,N,M,t,Ig,l,r,IS=B
            ns=[x for x,_ in M.roots()]
            assert len(ns)==3
            ys=[l,r,t,*ns,F(0),F(1)]
            NC=X*(X-1)*N
            aa=F(1)
            def wt(y):
                v,u=divmod(NC,X-y);assert u.is_zero() and not v(y).is_zero()
                return Ig(v)(aa)/v(y)
            w=[wt(y)for y in ys]
            u1=sum((z*(1-y)*G(1-y)for z,y in zip(w[:6],ys[:6])),F(0))
            A=u1*IS(l)
            B=w[1]*(G(r)*IS(l)-G(l)*IS(r))
            g=G(1)
            De=g*A-B*(1-r)*G(r)
            xs=[1-y for y in ns]+[1-r]
            for perm in permutations(range(4)):
                _,iq,ip,is_=perm
                q,s,b=(xs[i]for i in (iq,is_,ip))
                # Integral polynomials from the true P*(X-p)*(X-s) basis.
                H0=X*(X-1)*(X-b)*(X-s)
                vp,vq,vs=b*G(b),q*G(q),s*G(s)
                # Denominator-free true late masks, valid at the exact
                # singular paired last pivot as well as on its open chart.
                def rows(v):
                    I=Ig(v)
                    if is_==3:
                        return (De*I(b)-vp*(A*I(1)+B*I(s)),vp*I(q)-vq*I(b))
                    def mask(x,w,j):
                        f=vs*I(x)-w*I(s)
                        if j==3:f=B*f+A*(vs*I(1)-g*I(s))
                        return f
                    return mask(b,vp,ip),mask(q,vq,iq)
                c,d0=rows(H0)
                e,f=rows(X*H0)
                if (c*f-e*d0).is_zero():return ("late",perm,d)
            ans.append((d,me))
        except (AssertionError,ZeroDivisionError,ValueError) as e:
            return ("guard",d)
    return tuple(ans)

# Cover *all* residues for the first four primes; use only the
# unresolved rational height classes for the final three refinements.
H=100
domain=[(a,b)for b in range(1,H+1)for a in range(-H,H+1)
        if gcd(a,b)==1 and a not in (0,b) and 2*a!=b]
assert len(domain)==12172
left=domain[:]
tot=0
table=((101,101,85,307,1815),(103,103,77,280,441),(107,107,80,293,99),
       (109,109,74,258,28),(113,28,19,67,9),(127,9,8,18,1),(131,1,1,1,0))
for p,nt,ng,nfac,nleft in table:
    assert S.isprime(p)
    residues=list(range(p)) if p<=109 else sorted({a*pow(b,-1,p)%p for a,b in left if b%p})
    assert len(residues)==nt
    good={}
    for z in residues:
        c=test(p,z)
        if c and isinstance(c[0],tuple):
            assert sum(d for d,_ in c)==24 and all(e in [1,2,3]for _,e in c)
            good[z]=c
    if p==101:
        assert set(range(p))-set(good)=={0,1,12,13,18,23,37,39,47,51,54,63,69,87,95,98}
        assert sorted(good[41])==[(10,2),(14,2)]
    assert len(good)==ng and sum(map(len,good.values()))==nfac
    left=[(a,b)for a,b in left if b%p==0 or a*pow(b,-1,p)%p not in good]
    assert len(left)==nleft
    if p==127:assert left==[(56,57)]
    tot+=nfac
    print(p,nt,ng,nfac,nleft,flush=True)
assert not left and tot==1224
print("Exact bounded rational census complete:",len(domain),"first clocks;",24*tot,"guarded late determinants")
