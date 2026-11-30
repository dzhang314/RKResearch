#!/usr/bin/env python3
"""Exact bivariate elimination for the original one-one first-clean gap."""
from itertools import permutations
from math import factorial
from poly import *

try:
    from flint import nmod_mpoly_ctx,nmod_poly
except ImportError:
    nmod_mpoly_ctx=nmod_poly=None

RAW_EXPECTED=(838,689,93655,23510)
NORM_EXPECTED=(838,873,126622,4038)
# The raw FLINT subsidiary product has the original leading multipliers.
# The independent stdlib test compares the actual monic multiplication norms.

def interpolate(values,p):
    f=[]; H=[1]
    for x,v in enumerate(values):
        delta=(v-ev(f,x,p))*inv(ev(H,x,p),p)%p
        f=add(f,scale(H,delta,p),p)
        H=mul(H,[-x,1],p)
    assert all(ev(f,x,p)==v for x,v in enumerate(values))
    return f

def all_forms(p):
    """F*_j as a polynomial in X with coefficients in F_p[lambda]."""
    L=[(1,-j) for j in range(1,8)]
    F=[]
    for j in range(7):
        F.append([scale(product(L[:j]+L[m+1:],p),
                        GP[m]*(-1)**(m-j)*factorial(m)//factorial(j),p)
                  for m in range(j,7)])
    def at(r):
        out=[[] for _ in range(7)]
        for j,f in enumerate(F):
            for k,h in enumerate(f):
                out[k]=add(out[k],scale(h,pow(r,j,p),p),p)
        return out
    return at

def sparse(f,ctx):
    return ctx.from_dict({(j,k):v for k,a in enumerate(f) for j,v in enumerate(a) if v})

def flatten(f,p):
    out=[0]*(f.degrees()[0]+1)
    for (j,k),v in f.to_dict().items():
        assert not k
        out[j]=int(v)%p
    return trim(out)

def branch(p, want, want_norm):
    roots,beta=grid(p)
    form=all_forms(p)
    F0=form(0)
    top=GP[6]*factorial(6)%p
    assert F0[6]==[top] and top
    invtop=inv(top,p)
    fac=product(([1,-j] for j in range(1,7) for _ in range(7-j)),p)
    assert len(fac)==22
    ctx=nmod_mpoly_ctx.get(('lam','X'),modulus=p) if nmod_mpoly_ctx else None
    if ctx is not None:
        lam,X=ctx.gens()
        f0_f=sparse(F0,ctx)
    norm_product=1
    raw_product=1
    count=0
    for a in roots:
        Fa=form(a)
        assert Fa[6]==F0[6]
        aval=lambda f,t:[ev(c,t,p) for c in f]
        resultat=lambda t:resultant(aval(F0,t),aval(Fa,t),p)
        # The degree <=31 proof is in the manuscript: total-degree and
        # five genuine common leading roots, not extrapolation from samples.
        R=interpolate([resultat(t) for t in range(32)],p)
        assert len(R)==32 and all(ev(R,t,p)==resultat(t) for t in range(32,41))
        if ctx is not None:
            assert R==flatten(f0_f.resultant(sparse(Fa,ctx),1),p)
        Q,rem=divrem(R,fac,p)
        assert not rem and len(Q)==11,(p,a,"exact degree-ten quotient")
        M=norm(Q,p)

        def qreduce(f):return divrem(f,M,p)[1]
        def qadd(f,g):return add(f,g,p)
        def qmul(f,g):return qreduce(mul(f,g,p))
        def qs(f,k):return scale(f,k,p)

        # Ring K[X]/F0 with K = Fp[lam]/M. F0 is monic after inverting
        # a fixed nonzero constant; this is not division by a candidate.
        fm=[qreduce(qs(f,invtop)) for f in F0[:6]]
        def xr(f):
            f=[qreduce(v) for v in f]
            for j in range(len(f)-1,5,-1):
                y=f[j]
                if y:
                    for k in range(6):
                        f[j-6+k]=qadd(f[j-6+k],qs(qmul(y,fm[k]),-1))
            f=f[:6]
            return f+[[] for _ in range(6-len(f))]
        def xa(f,g):
            return [qadd(a,b) for a,b in zip(f,g,strict=True)]
        def xs(f,k):
            return [qs(a,k) for a in f]
        def xm(f,g):
            v=[[] for _ in range(11)]
            for j,a in enumerate(f):
                if a:
                    for k,b in enumerate(g):
                        if b:
                            v[j+k]=qadd(v[j+k],qmul(a,b))
            return xr(v)
        def xx(f):
            a=[[]]+f[:5]
            e=f[5]
            return [qadd(x,qs(qmul(e,y),-1)) for x,y in zip(a,fm)] if e else a
        def xp(vs):
            a=[[1],[],[],[],[],[]]
            for b in vs:
                a=xm(a,b)
            return a
        def compute_norm(f):
            # Multiplication by f on the six-coordinate quotient, then a
            # division-free subset determinant over the possibly non-field K.
            cols=[f]
            for _ in range(5):
                cols.append(xx(cols[-1]))
            dp=[[] for _ in range(64)]
            dp[0]=[1]
            for mask in range(63):
                i=mask.bit_count()
                if not dp[mask]:
                    continue
                for j in range(6):
                    if mask>>j&1:
                        continue
                    s=-1 if (mask>>(j+1)).bit_count()%2 else 1
                    target=mask|(1<<j)
                    dp[target]=qadd(dp[target],qs(qmul(dp[mask],cols[j][i]),s))
            return dp[-1]

        rs,C=signed_constants(a,roots,p)
        P={r:xs(xm(xr(form(r)),xr([[0,r],[-1]])),inv(r*(r-a),p)) for r in rs}
        factors={r:xs(xp(P[t] for t in rs if t!=r),C[r]) for r in rs}
        Z=[[ ],[],[],[],[],[]]
        K0=Z
        K1=Z
        for r in rs:
            K0=xa(K0,factors[r])
            K1=xa(K1,xs(factors[r],r))
        K2={r:xa(K1,xs(K0,-r)) for r in rs}
        if ctx is not None:
            P_f={r:(lam*r-X)*sparse(form(r),ctx)*inv(r*(r-a),p) for r in rs}
            factors_f={r:prod((P_f[t] for t in rs if t!=r),start=ctx.constant(1))*C[r] for r in rs}
            K0_f=sum(factors_f.values())
            K1_f=sum(r*f for r,f in factors_f.items())
        for r,s in permutations(rs,2):
            A,B=tap_constants(r,s,beta,p)
            E=xs(xa(xs(xm(P[r],K2[s]),-A),xs(xm(P[s],K2[r]),B)),inv(s-r,p))
            S=compute_norm(E)
            assert gcd(M,S,p)==[1],(p,a,r,s,"joint root")
            norm_result=resultant(M,S,p)
            assert norm_result
            if ctx is not None:
                E_f=(-A*P_f[r]*(K1_f-s*K0_f)+B*P_f[s]*(K1_f-r*K0_f))*inv(s-r,p)
                Sf=flatten(f0_f.resultant(E_f,1),p)
                rm=qreduce(Sf)
                assert S==qs(rm,pow(invtop,E_f.degrees()[1],p)),(p,a,r,s,"independent norm")
                raw=resultant(Q,rm,p)
                assert raw==int(nmod_poly(Q,p).resultant(nmod_poly(rm,p)))!=0
                raw_product=raw_product*raw%p
            norm_product=norm_product*norm_result%p
            count+=1
    assert count==120 and norm_product==want_norm,(p,norm_product)
    if ctx is not None:
        assert raw_product==want,(p,raw_product)
    print(f"{p}: six degree-31 anchor resultants, degree-ten quotients; 120 unit signed norms, product {norm_product}"
          + (f", independent FLINT raw {raw_product}." if ctx is not None else "."))

for p,v,n in zip(PRIMES,RAW_EXPECTED,NORM_EXPECTED,strict=True):
    branch(p,v,n)
print("Stdlib interpolation, polynomial quotient, division-free norm and Euclidean gcd complete"
      + ("; FLINT independently agrees." if nmod_mpoly_ctx else "."))
