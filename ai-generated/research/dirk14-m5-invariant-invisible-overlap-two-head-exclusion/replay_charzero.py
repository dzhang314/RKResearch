#!/usr/bin/env python3
"""Exact Q(r)[L,V] determinant replay of the paid two-head eliminants.

Unlike the older split-prime interpolation, this computes both complete
characteristic-zero resultants before any reduction. The norm is a
three-column synthetic remainder determinant, not a CAS resultant call.
"""
from itertools import permutations
from math import isqrt, prod

from flint import fmpq_mpoly_ctx, fmpz_mod_poly_ctx

D=(1,-27,225,-825,1485,-1287,429)
SPLIT={
    202751: (8122,39185,86172,116580,163567,194630),
    202987: (9318,19286,22445,180543,183702,193670),
}
PRODUCTS={202751:(93732,66038),202987:(51822,74359)}

R=fmpq_mpoly_ctx.get(("r","L","V"),ordering="lex")
r,L,V=R.gens()
one=R.constant(1)
zero=R.constant(0)
Dr=sum(c*r**i for i,c in enumerate(D))

def reduce_r(f):
    return divmod(f,Dr)[1]

def exact_divide(f,g):
    quotient,rem=divmod(f,g)
    assert not rem.to_dict(), ("inexact division",g)
    return quotient

def hom(coeffs,x,z,n):
    assert len(coeffs)<=n+1
    return sum((c*x**i*z**(n-i) for i,c in enumerate(coeffs)),zero)

def unstack(f,axis):
    out=[{} for _ in range(f.degrees()[axis]+1)]
    for m,c in f.to_dict().items():
        aa=list(m)
        i=aa[axis]
        aa[axis]=0
        out[i][tuple(aa)]=c
    return [R.from_dict(q) for q in out]

def det3(cols):
    answer=zero
    for s in permutations(range(3)):
        sign=(-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))
        z=reduce_r(cols[0][s[0]]*cols[1][s[1]])
        answer += sign*reduce_r(z*cols[2][s[2]])
    return reduce_r(answer)

def cubic_resultant(p,A,B,C,E):
    """Res_V(A V³+B V²+C V+E,p), exact in Q(r)[L]."""
    pp=unstack(p,2)
    d=len(pp)-1
    # q_j = V^j A^max(0,j-2), represented in the monic cubic algebra.
    q=[(one,zero,zero),(zero,one,zero),(zero,zero,one)]
    for j in range(3,d+3):
        x,y,z=q[-1]
        q.append((-E*z,A*x-C*z,A*y-B*z))
    powers=[one]
    for _ in range(d):
        powers.append(powers[-1]*A)
    cols=[]
    for k in range(3):
        cols.append(tuple(
            reduce_r(sum((x*powers[d-max(0,i+k-2)]*q[i+k][j] for i,x in enumerate(pp)),zero))
            for j in range(3)))
    # The columns are A^d times multiplication by p.
    # The cubic resultant is A^d times the multiplication norm.
    return exact_divide(det3(cols),A**(2*d))

def characteristic_zero():
    # P_r is the exact synthetic quotient of D by X-r.
    p=[zero]*6
    p[5]=D[-1]*one
    for i in range(4,-1,-1):
        p[i]=D[i+1]+r*p[i+1]
    assert not reduce_r(1+r*p[0]).to_dict()
    P=[p[i]*r**i*V**(5-i) for i in range(6)]

    J,K,M=L+1,3*L+5,4*L+5
    A,B,C,E=5*J*K*M,-12*K*M,36*K,-24*one
    cub=[E,C,B,A]
    Q=[zero,E/2,C/3,B/4,A/5]
    a1,k0=(5-3*L)/30,-L/30
    Qs=[a1*Q[i] if i<len(Q) else zero for i in range(6)]
    for i,g in enumerate(cub):
        Qs[i+1] -= k0*g
        Qs[i+2] += k0*L*g
    n,w=35-L,5*L*(L+5)
    pf,qf=hom(P,one,L,5),hom(Q,one,L,4)
    ps,qs=a1*hom(P,n,w,5),hom(Qs,n,w,5)
    den=L*qf*qs*(n*L-w)
    Es=(ps*L*qf-pf*qs)*L*w
    Fs=pf*qs*n*L-ps*L*qf*w
    hh0,hh1=A*V**2+B*V+C,A*V+B
    pow2=[(one,zero)]
    for _ in range(5):
        x,y=pow2[-1]
        pow2.append((-hh0*y,A*x-hh1*y))
    num=[zero,zero]
    for i in range(6):
        t=den*P[i]-(Fs*Q[i] if i<5 else zero)-(Es*Q[i-1] if i else zero)
        for j in range(2):
            num[j] += t*A**(5-i)*pow2[i][j]
    g0=L**3*J*K**5*M**3*(L-5)*(3*L-5)
    stripped=[exact_divide(reduce_r(f),g0) for f in num]
    assert [f.degrees()[2] for f in stripped]==[10,9]
    assert [max(i[1]+i[2] for i in f.to_dict()) for f in stripped]==[31,30]
    raw=[cubic_resultant(f,A,B,C,E) for f in stripped]
    assert [f.degrees()[1] for f in raw]==[62,62]
    g1=J**8*K**3*M**6
    answer=[exact_divide(f,g1) for f in raw]
    assert [f.degrees() for f in answer]==[(5,45,0),(5,45,0)]
    print("characteristic zero: exact initial divisors, cubic resultants of degrees 62/62, exact final divisors, residual degrees 45/45")
    return answer

def check_split(answer):
    P31=fmpz_mod_poly_ctx(31)
    assert P31(list(D)).degree()==6 and P31(list(D)).is_irreducible()
    print("degree-six field ingress: D irreducible modulo 31")
    for p,roots in SPLIT.items():
        assert p > 1 and all(p % j for j in range(2,isqrt(p)+1))
        C=fmpz_mod_poly_ctx(p)
        f=C(list(D))
        assert f.degree()==6 and len(set(roots))==6
        assert all(int(f(t))==0 for t in roots)
        # Inspect all rational coefficient denominators before any specialization.
        denoms=[int(v.denominator) for q in answer for v in q.to_dict().values()]
        assert all(d%p for d in denoms)
        leads=[[],[]]
        for t in roots:
            a=[]
            for j,q in enumerate(answer):
                coeffs=[0]*46
                for (rk,lk,vk),c in q.to_dict().items():
                    assert vk==0
                    coeffs[lk]=(coeffs[lk]+int(c.numerator)*pow(int(c.denominator),-1,p)*pow(t,rk,p))%p
                f=C(coeffs)
                assert f.degree()==45
                leads[j].append(int(f[45]))
                a.append(f)
            assert a[0].gcd(a[1]).degree()==0
        z=tuple(prod(m)%p for m in leads)
        assert z==PRODUCTS[p],(p,z)
        print(f"{p}: six specializations of exact residuals, coprime degree 45/45, leading products {z}")

if __name__=="__main__":
    check_split(characteristic_zero())
