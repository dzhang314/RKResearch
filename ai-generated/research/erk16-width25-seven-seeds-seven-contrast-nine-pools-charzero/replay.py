#!/usr/bin/env python3
"""Extra finite checks and exact expansions for the nine-pool characteristic-zero lift."""
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path
from runpy import run_path

from flint import (
    fmpq, fmpq_mpoly_ctx, fmpq_poly, fmpz_mod_poly_ctx, fq_default_ctx,
    fq_default_poly_ctx, nmod_mpoly_ctx, nmod_poly,
)

prior = run_path(str(Path(__file__).resolve().parent.parent /
                     'erk16-width25-seven-seeds-seven-contrast-nine-pools-103' /
                     'replay.py'))
P, X, u, v, x, z, zero = (prior[k] for k in ('P','X','u','v','x','z','zero'))
inv, jacobi, ev, exact, cof, gcd, specialize, kernel, tools = (
    prior[k] for k in ('inv','jacobi','ev','exact','cof','gcd','specialize','kernel','tools')
)


def univariate(poly):
    assert poly.degrees()[1:] == (0,0)
    return nmod_poly([int(poly[(j,0,0)]) for j in range(poly.degrees()[0]+1)],P)


def monic(a):
    return a*inv(int(a[a.degree()]))


def compact_integral():
    """Add every specialization of the marked endpoints, not just ordinary clocks."""
    B, nu, W, forms = prior['build']()
    G = univariate(gcd([a.resultant(b,'v') for a,b in combinations(forms,2)]))
    assert G.degree() == 768
    factors = G.factor()[1]
    assert len(factors) == 19
    fields = fmpz_mod_poly_ctx(P)
    pairs = []
    for f,_ in factors:
        F = fq_default_ctx(modulus=fields([int(c) for c in f]),
                           fq_type='FQ_NMOD',var='w')
        K = fq_default_poly_ctx(F)
        U = F.gen()
        d = specialize(nu,U,K,F)
        if d.is_zero(): continue
        g = gcd([specialize(e,U,K,F) for e in forms])
        assert not g.is_zero()
        while (h := g.gcd(d)).degree() > 0: g //= h
        if g.degree():
            parts = g.factor()[1]
            assert f.degree() == 1 and len(parts) == 1 and parts[0][0].degree() == 1
            assert parts[0][1] == (10 if U == 1 else 5)
            pairs.append((int(U),int(-parts[0][0][0]/parts[0][0][1])))
    want = [(19,36),(32,59),(36,19),(59,32),(64,68),(65,65),(68,64)]
    assert sorted(pairs) == [(1,1)]+want
    prior['split_independent'](W,want)
    prior['split_dependent'](B)
    f = nmod_poly([sum(int(c) for (i,j,k),c in W.to_dict().items() if k==n)%P
                   for n in range(7)],P)
    assert f.degree() == 6 and f.factor()[1] == [(monic(f),1)]
    F = fq_default_ctx(P,6,'w')
    K = fq_default_poly_ctx(F)
    rr = [t for t,m in K([int(c) for c in f]).roots()]
    assert len(rr) == 6
    outer,val,_,_ = tools(F)
    base = kernel(outer(F(1),F(0)),5,F)
    assert len(base) == 2
    for a,b in combinations(rr,2):
        assert not kernel([[val(q,t) for q in base] for t in (a,b)],2,F)
    print('compact integral pencil: eight pairs at nonzero nu; extra endpoint 15 ranks')


def check_jacobi_and_one_outer_escape():
    A,B = jacobi(6),jacobi(7)
    assert A.gcd(B).is_one() and A.gcd(A.derivative()).is_one()
    assert B.gcd(B.derivative()).is_one()
    assert all(f(t)!=0 for f in (A,B) for t in (0,1))
    QX = fmpq_poly([0,1])
    for n,f in ((6,A),(7,B)):
        h=(QX*(1-QX))**(n+1)
        for _ in range(n): h=h.derivative()
        h,rem=divmod(h,QX*(1-QX))
        assert rem.is_zero()
        h/=h[n]
        assert h(1-QX)==(-1)**n*h
        assert all(((QX*(1-QX))*QX**j*h).integral()(1)==0 for j in range(n))
        assert f==nmod_poly([int(c.numerator)*inv(int(c.denominator))%P for c in h],P)
    ctx=nmod_mpoly_ctx.get(('y','a'),P)
    y,a=ctx.gens()
    e=lambda f,j: sum((int(c)*j**k for k,c in enumerate(f)),ctx.constant(0))
    R=exact(e(A,a)*e(B,y)-e(B,a)*e(A,y),y-a)
    Q=y*y-6*inv(5)*a*y+3*inv(10)*a*a
    H,rem=divmod(R,Q)
    assert R==H*Q+rem and rem.degrees()==(1,12)
    rs=[sum((c*a**k for (j,k),c in rem.to_dict().items() if j==n),ctx.constant(0))
        for n in range(2)]
    assert rs[0].gcd(rs[1]).is_one()
    print('one outer escape: quadratic-remainder degrees 12/11 and gcd one')


def adjacent_forms():
    """Monic degree-seven finite polynomial B + parameter A."""
    A,B=jacobi(6),jacobi(7)
    T=exact(ev(A,u)*ev(B,x)-ev(B,u)*ev(A,x),x-u)
    rho=T.compose(u,v,z)
    W=exact(T-rho,x-z)
    oldrows=[[u**k*inv(k+n+1) for k in range(5)] for n in (1,2)] + [
        [sum(((-1)**j*comb(k,j)*v**j*inv(j+n+1) for j in range(k+1)),zero)
         for k in range(5)] for n in (1,2)]
    raw=cof(oldrows)
    assert gcd(raw)==u*v
    cf=[exact(f,u*v) for f in raw]
    q=sum((f*x**k for k,f in enumerate(cf)),zero)
    tail=lambda n:(1-x**n)*inv(n)
    left=exact(sum((f*(x**(k+3)*inv(k+3)-u*x**(k+2)*inv(k+2))
                    for k,f in enumerate(cf)),zero),x**2*(x-u)**2)
    right=exact(sum((f*(z*tail(k+1)-(1+z)*tail(k+2)+tail(k+3))
                     for k,f in enumerate(cf)),zero),(x-1)**2*(x-z)**2)
    res0=W.resultant(q,'x')
    res1=zero
    for i in range(6):
        c=nmod_poly([1],P)
        for j in range(6):
            if i!=j: c=c*(X-j)*inv((i-j)%P)
        res1+=int(c[1])*W.resultant(q+i,'x')
    E=[res0,res1,W.resultant(left,'x'),W.resultant(right,'x')]
    assert [f.degrees() for f in [rho,W,cf[4]]+E]==[
        (6,6,0),(6,5,5),(4,4,0),(54,40,0),(48,32,0),(43,35,0),(48,35,0)]
    return A,rho,cf[4],E


def projected_adjacent():
    A,rho,c4,E=adjacent_forms()
    profiles=[E,[c4,E[0],E[2],E[3]],[c4,E[0],E[1],E[3]],[c4,E[0],E[1],E[2]]]
    values=[monic(univariate(gcd([rho.resultant(f,'v') for f in row]))) for row in profiles]
    assert values==[A**8]+[nmod_poly([1],P)]*3
    print('one nonouter escape: projected gcds A6^8, 1, 1, 1 (A6(u) cannot vanish)')


def quadratic_outer_limit():
    """Certified coefficients of the two different second-order restrictions."""
    C=fmpq_mpoly_ctx.get(('s','k','c','d'))
    s,k,c,d=C.gens()
    e=-s+k*s*s
    q3=-3*s-fmpq(15,2)*d*s*s-20*c*s**3
    q4=fmpq(21,10)*s*s+7*d*s**3+21*c*s**4
    rr=[c+d+1+q3+q4,-d-2-3*q3-4*q4,1+3*q3+6*q4,-q3-4*q4,q4]
    I=rr[3]+3*rr[2]*e+fmpq(15,2)*rr[1]*e*e+20*rr[0]*e**3
    II=rr[4]-fmpq(21,10)*rr[2]*e*e-7*rr[1]*e**3-21*rr[0]*e**4
    exact(I-fmpq(3,5)*(5*k+6)*s*s,s**3)
    exact(II-fmpq(7,10)*(6*k+7)*s**3,s**4)
    assert (-6*inv(5)+7*inv(6))%P!=0
    print('two outer escapes: exact second-order residues -6/5 and -7/6 differ')


def two_escapes_grid():
    # Roles: two ordered outer marks, two inner marks, two missing, two unused.
    A=jacobi(6)
    fac=A.factor()[1]
    assert all(m==1 for f,m in fac)
    split=lcm(*(f.degree() for f,m in fac))
    assert split==6
    F=fq_default_ctx(P,split,'w')
    K=fq_default_poly_ctx(F)
    rr=[a for a,m in K([int(c) for c in A]).roots()]
    assert len(rr)==6 and len(set(rr))==6 and all(a!=0 and a!=1 for a in rr)
    outer,val,left,right=tools(F)
    count=0
    for es in combinations(range(8),2):
        if es==(0,1):continue
        finite=tuple(i for i in range(6) if i not in es)
        cap=min(4,4-2*sum(i<2 for i in es),4-sum(i in (4,5) for i in es),
                3 if any(i in (2,3) for i in es) else 4)
        QI=[[F(i==j) for i in range(5)] for j in range(cap+1)]
        for tups in permutations(rr,len(finite)):
            m=dict(zip(finite,tups))
            rows=[]
            if 0 in m: rows+=outer(m[0],F(0))[:2]
            if 1 in m: rows+=outer(F(0),m[1])[2:]
            if 2 in m:
                if 0 in m:rows.append([left(q,m[0],m[2]) for q in QI])
                else:rows.append([m[2]**j*F(inv(j+2)) for j in range(cap+1)])
            if 3 in m:
                if 1 in m:rows.append([right(q,m[1],m[3]) for q in QI])
                else:rows.append([sum(((-1)**j*comb(k,j)*(1-m[3])**j*F(inv(j+2))
                                      for j in range(k+1)),F(0)) for k in range(cap+1)])
            for j in (4,5):
                if j in m:rows.append([m[j]**i for i in range(cap+1)])
            assert not kernel([row[:cap+1] for row in rows],cap+1,F)
            count+=1
    assert count==14400
    print('two escapes with at most one outer: A6 splitting degree 6 and 14400 ranks')


if __name__=='__main__':
    compact_integral()
    check_jacobi_and_one_outer_escape()
    projected_adjacent()
    quadratic_outer_limit()
    two_escapes_grid()
