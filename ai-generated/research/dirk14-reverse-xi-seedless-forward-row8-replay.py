#!/usr/bin/env python3
"""Seedless forward row 8, conditioned on the reverse degree-75 Xi base."""
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import sys
import warnings

import sympy as S

SUPPLIER_SHA = "85cdf916e0d130e1350ba80f910f553c10897539e80997f29acae269d04f45cd"
SUPPLIER_EXTERIOR_SHA = "cdace60d453c92584ea5aaafe078d95cf3af32377f42ab364bdb1e8570ddaa71"
SUPPLIER_THETA_PAIR_SHA = "1e3796b203f4526ec7dec5dbd6875aa12187270e0d5d8e3a9f73d88bf0e0a4ec"
assert len(sys.argv) == 2 or (len(sys.argv) == 3 and sys.argv[2] == "--seeded-row8")
supplier = Path(sys.argv[1])
source = supplier.read_bytes()
assert sha256(source).hexdigest() in (SUPPLIER_SHA, SUPPLIER_EXTERIOR_SHA, SUPPLIER_THETA_PAIR_SHA)
G = {"__name__": "_xi_seedless_row8_supplier", "__file__": str(supplier)}
exec(compile(source, str(supplier), "exec"), G)
p = 1013

# Proper (4,6) contact: normalized p_1=1, m_4=-4/35. These are
# the scalar bank moments, not auxiliary tableau variables.
a, t = S.symbols("a t")
pc = [S.Integer(1), -3*(t+1)/(2*a), (t+1)*(t+2)/(2*a**2),
      -(t+1)*(t+2)*(t+3)/(24*a**3)]
u = pc[1]
rho = S.cancel(pc[2]/u**2)
M = dict(enumerate(map(S.factor, [
    -S.Rational(2,315)*(3*rho-1)*(9*rho-4)*u**2,
    -(9*rho-4)*u/105, -S.Rational(4,35), 6/(7*u),
    -12/(7*rho*u**2), 18/(rho*(9*rho-1)*u**3)
]), 2))
def momden(n):
    return prod(n+j for j in range(1, 8))
for n in (0, 1):
    M[n] = S.together(sum(
        M[k]*S.Rational(momden(k), momden(n))
        * prod(S.Rational(n-j, k-j) for j in range(2,8) if j != k)
        for k in range(2, 8)
    ))

clear = 1400*a**3*(t+1)*(t+2)*(t+3)
U = S.cancel(clear*sum(pc[i]*(M[i+1]-a*M[i]) for i in range(4)))
V = S.cancel(clear*sum(pc[i]*M[i+1]/(i+2) for i in range(4)))
assert (S.degree(U,t), S.degree(V,t)) == (7, 6)
rho_a = S.Poly(S.resultant(U, V, t), a).primitive()[1]
assert rho_a.degree() == 42 and min(j for (j,), _ in rho_a.terms()) == 19
rho_a = S.Poly(rho_a.as_expr()/a**19, a)
assert rho_a.degree() == 23 and rho_a.nth(0)
coeff = [int(rho_a.nth(i)) % p for i in range(24)]
assert coeff[0] and coeff[-1]

# Q = a^3 [U (J p)/X - V (X-a) p/X]. The extra a^3 clears
# the actual contact-profile denominators, not numerical clock cases.
qsym = [S.cancel(a**4*V*pc[0])] + [
    S.cancel(a**3*(U*pc[i-1]/(i+1)-V*(pc[i-1]-a*(pc[i] if i<4 else 0))))
    for i in range(1,5)
]
assert [S.degree(c,t) for c in qsym] == list(range(6,11))
assert S.Poly(qsym[-1],t).LC() == -S.Rational(1,24)
for c in qsym[2:]:
    assert c.subs(t,-1) == 0 or S.cancel(c.subs(t,-1)) == 0
for c in qsym[3:]:
    assert c.subs(t,-2) == 0 or S.cancel(c.subs(t,-2)) == 0
qmaps = [S.Poly(q,t,a).terms() for q in qsym]

nn, ss = G["data"](p)
n = nn[2]
assert len(n) == 76 and n[-1] == 996 and ss[2][0] == 0
assert G["gcd"](n, [j*c % p for j,c in enumerate(n) if j], p) == [1]
with warnings.catch_warnings():
    warnings.simplefilter("ignore", G["SymPyDeprecationWarning"])
    fac = [([int(c)%p for c in f.all_coeffs()[::-1]], e)
           for f,e in S.factor_list(S.Poly.from_list(n[::-1],S.Symbol("z"),modulus=p))[1]]

prod_base = [1]
duties = []
for f, exponent in fac:
    assert exponent == 1 and f[-1] == 1
    prod_base = [int(c) for c in G["iprod"](prod_base,f,p)]
    K, cf, _ = G["xi_residue_data"](f,p,True)

    # The actual proper forward clock is a=1-Y on the reflected clock fibre.
    # Check that the homogeneous zero-denominator branch is a unit here.
    rho_ref = [K.lift(sum((-1)**j*comb(i,j)*coeff[i] for i in range(j,24)))
               for j in range(24)]
    G["pinv"](rho_ref,cf,K)

    # Over each residue field the elected Xi triple already accounts for
    # degree 3 by linear/quadratic factors. After extracting ALL factors
    # of degree 1 or 2, a nonconstant remainder of degree 3 or 4 is
    # irreducible; check the full moving polynomial product.
    A1,A2 = G["low_degree_factors"](cf,p**K.d,K)
    factors = A1+A2
    rest = cf
    for factor in factors:
        rest, rem = G["pd"](rest,factor,K)
        assert not rem
    if len(rest)>1:
        assert len(rest) in (4,5)
        factors = factors+[rest]
    else:
        assert len(rest)==1 and not K.nz(K.minus(rest[0],K.one))
    prod_clock = [K.one]
    for factor in factors:
        assert not K.nz(K.minus(factor[-1],K.one))
        prod_clock = G["pm"](prod_clock,factor,K)
    assert len(prod_clock)==8 and all(not K.nz(K.minus(x,y)) for x,y in zip(prod_clock,cf))

    # Forward monic moving P_sigma(X) is -cf(1-X).
    cf0 = [G["sumK"]([K.scl(cf[i],(-1)**(j+1)*comb(i,j)) for i in range(j,8)],K)
           for j in range(8)]
    for factor in factors:
        E = G["Efield"](K,factor)
        Y = G["prem"]([K.zero,K.one],factor,K)
        a0 = E.minus(E.one,Y)
        E.inv(a0)
        C, rem = G["pd"]([E.lift(c) for c in cf0],[E.minus(E.zero,a0),E.one],E)
        assert not rem and len(C)==7
        E.inv(C[0])
        assert not E.nz(E.minus(C[-1],E.one))
        ap = [E.one]
        for _ in range(max(i for q in qmaps for (_,i),_ in q)):
            ap.append(E.times(ap[-1],a0))

        Q = []
        for terms in qmaps:
            q = [E.zero]*(max(j for (j,_),_ in terms)+1)
            for (j,i),c in terms:
                val = int(S.numer(c))*pow(int(S.denom(c)),-1,p)%p
                q[j]=E.plus(q[j],E.times(E.lift(K.lift(val)),ap[i]))
            Q.append(G["ptr"](q,E))
        assert [len(z)-1 for z in Q]==list(range(6,11))
        assert not E.nz(E.minus(Q[-1][-1],E.lift(K.lift(-pow(24,-1,p)))))

        # Multiply by the quartic leader once per X-leading cancellation.
        R = [[c] if E.nz(c) else [] for c in C]
        for i in range(6,3,-1):
            for j in range(i):
                val=G["pm"](Q[-1],R[j],E)
                if j>=i-4:
                    val=G["ps"](val,G["pm"](R[i],Q[j-i+4],E),E)
                R[j]=val
            R.pop()
        assert len(R[0])==31
        paid = [E.lift(K.lift(j)) for j in (2,5,4,1)] # (t+1)^2(t+2)
        reduced=[]
        for v in R:
            q, rem = G["pd"](v,paid,E)
            assert not rem
            reduced.append(q)
        assert len(reduced[0])==28
        E.inv(reduced[0][-1])
        gg=reduced[0]
        for v in reduced[1:]:
            if v:
                gg=G["pg"](gg,v,E)
        assert len(gg)==1
        duties.append((K.d,len(factor)-1))
assert prod_base==[v*pow(n[-1],-1,p)%p for v in n]
assert len(duties)==24 and sum(d*k for d,k in duties)==525
print("Reverse Xi-/seedless forward row8:",p,"base/fibres",duties)
print("Paid exact factor (t+1)^2(t+2); monic degree 27; residual gcd 1 throughout; rank",525*27)

if len(sys.argv) == 3:
    from itertools import permutations
    from random import Random

    # Share the exact contact profile and moments computed by the default
    # seedless path. Scale p by the paid a^3 in both seeded polynomials.
    Um, Vm = S.Poly(U,t,a).terms(), S.Poly(V,t,a).terms()
    p_maps = [S.Poly(S.cancel(a**3*c),t,a).terms() for c in pc]

    class SplitExtension:
        def __init__(self, B, F):
            self.B,self.F=B,F
            self.n=len(F)-1
            self.p,self.d=B.p,B.d*self.n
            self.zero,self.one,self.gen=[],[B.one],[B.zero,B.one]
        def lift_base(self,a):
            return [a] if self.B.nz(a) else []
        def lift(self,a):
            return self.lift_base(self.B.lift(a))
        def plus(self,a,b):
            return G["pa"](a,b,self.B)
        def minus(self,a,b):
            return G["ps"](a,b,self.B)
        def scl(self,a,k):
            return G["ptr"]([self.B.scl(x,k) for x in a],self.B)
        def nz(self,a):
            return bool(a)
        def times(self,a,b):
            B=self.B
            r=G["pm"](a,b,B)
            for k in range(len(r)-1,self.n-1,-1):
                z=r[k]
                if B.nz(z):
                    for j in range(self.n):
                        r[k-self.n+j]=B.minus(r[k-self.n+j],B.times(z,self.F[j]))
            return G["ptr"](r[:self.n],B)
        def inv(self,a):
            return G["pinv"](a,self.F,self.B)

    rng=Random(21187)
    def random_elem(K):
        if isinstance(K,SplitExtension):
            return G["ptr"]([random_elem(K.B) for _ in range(K.n)],K.B)
        return K.lift([rng.randrange(K.p) for _ in range(K.d)])

    def power(K,x,n):
        z=K.one
        while n:
            if n&1:
                z=K.times(z,x)
            n//=2
            if n:
                x=K.times(x,x)
        return z

    def square_root(K,v):
        if not K.nz(v):
            return K.zero
        o=K.p**K.d-1
        h,s=o,0
        assert not K.nz(K.minus(power(K,v,o//2),K.one))
        while h%2==0:
            h//=2
            s+=1
        for _ in range(64):
            z=random_elem(K)
            if K.nz(z) and K.nz(K.minus(power(K,z,o//2),K.one)):
                break
        else:
            raise ValueError("failed to find a nonsquare")
        b,r,c=power(K,z,h),power(K,v,(h+1)//2),power(K,v,h)
        while K.nz(K.minus(c,K.one)):
            i,w=1,K.times(c,c)
            while K.nz(K.minus(w,K.one)):
                w=K.times(w,w)
                i+=1
            assert i<s
            d=power(K,b,2**(s-i-1))
            r=K.times(r,d)
            b=K.times(d,d)
            c=K.times(c,b)
            s=i
        assert not K.nz(K.minus(K.times(r,r),v))
        return r

    def all_nodes(K,cf):
        A1,A2=G["low_degree_factors"](cf,p**K.d,K)
        rest=cf
        for f in A1+A2:
            rest,rem=G["pd"](rest,f,K)
            assert not rem
        d=len(rest)-1
        assert d in (0,3,4)
        orig_lift=lambda a:a
        high=[]
        if d:
            L=SplitExtension(K,rest)
            orig_lift=L.lift_base
            node=L.gen
            for _ in range(d):
                high.append(node)
                node=power(L,node,p**K.d)
            assert not L.nz(L.minus(node,L.gen))
        else:
            L=K
        if A2:
            f=A2[0]
            disc=K.minus(K.times(f[1],f[1]),K.scl(f[0],4))
            assert K.nz(disc)
            if d%2==0 and L is not K:
                root0=square_root(L,orig_lift(disc))
            else:
                T=SplitExtension(L,[orig_lift(c) for c in f])
                high=[T.lift_base(c) for c in high]
                tmp=orig_lift
                orig_lift=lambda a:T.lift_base(tmp(a))
                L=T
                root0=L.plus(L.scl(L.gen,2),orig_lift(f[1]))
            ii=K.inv(disc)
            for j,f in enumerate(A2):
                di=K.minus(K.times(f[1],f[1]),K.scl(f[0],4))
                rr=root0 if j==0 else L.times(orig_lift(square_root(K,K.times(di,ii))),root0)
                negs=L.minus(L.zero,orig_lift(f[1]))
                high.append(L.scl(L.plus(negs,rr),pow(2,-1,p)))
                high.append(L.scl(L.minus(negs,rr),pow(2,-1,p)))
        roots=high+[orig_lift(K.minus(K.zero,f[0])) for f in A1]
        assert len(roots)==7 and all(L.nz(L.minus(a,b)) for a,b in permutations(roots,2))
        product=[L.one]
        for a in roots:
            product=G["pm"](product,[L.minus(L.zero,a),L.one],L)
        assert len(product)==len(cf) and all(
            not L.nz(L.minus(c,orig_lift(d0))) for c,d0 in zip(product,cf))
        nodes=[L.minus(L.one,a) for a in roots]
        # Earn the proper clock and the exact cubic leader at every fibre.
        assert all(L.nz(a) and L.nz(L.minus(L.one,a)) for a in nodes)
        assert all(L.nz(L.plus(a,b)) for a,b in permutations(nodes,2))
        return L,nodes

    def eval_contact(K,a0):
        powers=[K.one]
        for _ in range(7):
            powers.append(K.times(powers[-1],a0))
        def map_terms(terms):
            b=[K.zero]*(1+max(j for (j,i),_ in terms))
            for (j,i),c in terms:
                k=int(S.numer(c))*pow(int(S.denom(c)),-1,p)%p
                b[j]=K.plus(b[j],K.scl(powers[i],k))
            return G["ptr"](b,K)
        return [map_terms(ts) for ts in p_maps],map_terms(Um),map_terms(Vm)

    def values(K,P,v):
        f,jf,w=[],[],K.one
        for j,c in enumerate(P,1):
            w=K.times(w,v)
            f=G["pa"](f,[K.times(h,w) for h in c],K)
            jf=G["pa"](jf,[K.scl(K.times(K.times(h,w),v),pow(j+1,-1,p)) for h in c],K)
        return f,jf

    def check_pair(K,v,w,ctx):
        P,A,B=ctx
        def lin(A,c):
            return G["ptr"]([K.times(h,c) for h in A],K)
        pv,fv=values(K,P,v)
        pw,fw=values(K,P,w)
        v3=K.times(v,K.times(v,v))
        w3=K.times(w,K.times(w,w))
        kv=K.times(v3,K.minus(v,K.scl(w,2)))
        kw=K.times(w3,K.minus(K.scl(v,2),w))
        R=G["pa"](lin(pw,kv),lin(pv,kw),K)
        lead=K.scl(K.times(K.times(v3,w3),K.minus(K.times(v,v),K.times(w,w))),-pow(12,-1,p))
        assert len(R)==4 and K.nz(lead) and not K.nz(K.minus(R[-1],lead))
        iR=K.inv(lead)
        R=[K.times(c,iR) for c in R]
        x=lin(pv,K.times(K.minus(w,v),kw))
        y=G["pa"](lin(fv,K.times(w,kw)),lin(fw,K.times(v,kv)),K)
        # The term with V has an additional a. The caller includes it.
        T=G["prem"](G["pa"](G["pm"](x,B,K),G["pm"](y,A,K),K),R,K)
        assert len(G["pg"](R,T,K))==1,(K.d,"seeded resultant nonunit")

    receipt=[]
    for f,e in fac:
        assert e==1 and f[-1]==1
        K,cf,_=G["xi_residue_data"](f,p,True)
        L,nodes=all_nodes(K,cf)
        count=0
        for a0 in nodes:
            old=[x for x in nodes if L.nz(L.minus(x,a0))]
            P,A,B=eval_contact(L,a0)
            ctx=P,A,[L.times(a0,z) for z in B]
            for v,w in permutations(old,2):
                check_pair(L,v,w,ctx)
                count+=1
        assert count==210
        receipt.append((K.d,L.d,count))
    assert receipt==[(5,15,210),(8,24,210),(8,16,210),(18,36,210),(36,144,210)]
    print("Reverse Xi-/seeded forward row8:",p,"base/split/roles",receipt)
    print("Nonzero proper leaders; 1050 split checks; monic cubic units throughout; rank",75*7*6*5*3)
