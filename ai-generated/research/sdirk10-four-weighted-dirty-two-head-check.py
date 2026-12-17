#!/usr/bin/env python3
"""Exact shared four-dirty-head cuts for ordinary strict SDIRK10 at width 15."""
from itertools import combinations, permutations, product
from sympy import Poly, QQ, Rational, Symbol, expand, gcd

u, v = Symbol("u"), Symbol("v")
p = lambda f: Poly(f, u, domain=QQ)
def head(kind, d):
    k = 1 + 2*d - d*d
    h = -2 + d + 4*d*d - d**3 if kind == "A" else 1
    t = 3*d - 2 if kind == "A" else 0
    D3 = 4*d**3 - 12*d*d + 3*d + 2
    g = (h, k*h, -k*D3 if kind == "A" else k)  # common denominator 2*h
    Q = (-2*h + 2*t*(1+d), 4*h - 2*t*(2+d), -h + 2*t)
    guards = (k,h) + ((t,D3,d-1,d-2) if kind == "A" else ())
    def fourth(x):
        q0,q1,q2 = Q
        b = 6*h*(x-1) - 3*k*q1 - 2*q2*(k*(x+1)+x-1)
        m = 3*k*(q0*(x-1) + q1*(Rational(1,2)*x*x-x) + q2*(Rational(1,3)*x**3-x*x))
        return b,m  # common multiplier 6*h*k of B, mu(U)
    return h,g,guards,fourth

def unit_after_guards(polys, guards):
    r = p(0)
    for f in polys:
        r = gcd(r,p(f))
    assert not r.is_zero
    s = p(1)
    for f in guards:
        s *= p(f)
    assert not s.is_zero
    d0 = r.degree()
    while r.degree():
        t = gcd(r,s)
        if not t.degree():
            break
        r = r.exquo(t)
    assert r.degree() == 0
    return d0

counts = [0,0,0]
maxg = [0,0]
for a,b in product("AS",repeat=2):
    for pi in permutations(range(4),3):
        x = [1,1+u,1+2*u if a=="A" else 3-u,v]
        i0,i1,i2 = pi
        r = expand(x[i2]-2*x[i1]+x[i0] if b=="A" else x[i1]+x[i2]-2*x[i0]+2)
        different = 3 in pi
        if different:
            assert r.coeff(v)
            x[3] = -r.subs(v,0)/r.coeff(v)
        scale = 1+x[i0]
        d = x[i0]-x[i1]
        hf,gf,df,fwd = head(a,u)
        hr,g0,dr,rev = head(b,d)
        gr = dict(zip(pi,g0))
        known = [i for i in pi if i!=3]
        guards = (scale,*df,*dr,*(x[i]-x[j] for i,j in combinations(range(4 if different else 3),2)))
        if any(not p(f) for f in guards):
            assert different
            counts[0] += 1
            continue
        rows = [gf[i]*gr[j] - gf[j]*gr[i] for i,j in combinations(known,2)]
        if different:
            i = known[0]
            j, = set(range(3)).difference(pi)
            BF,MF = fwd(x[3])
            BR,MR = rev(scale-x[j])
            rows += [BF*gr[3]*gf[i] - 2*hf*MF*gr[i],
                     BR*gr[i]*gf[j] - 2*hr*MR*gf[i]]
            maxg[0] = max(maxg[0],unit_after_guards(rows,guards))
            counts[1] += 1
        else:
            rows += [r]
            if (a,b,pi) == ("A","A",(2,1,0)):
                rows += [fwd(1+u)[0]]
            maxg[1] = max(maxg[1],unit_after_guards(rows,guards))
            counts[2] += 1
assert counts == [6,66,24] and maxg == [5,1]
print("Exact four-label two-head guards: 6 inadmissible, 66 different, 24 same")
print("Largest raw gcd degrees before paid deflation:",maxg)


def lost_forward_ap():
    """Paid singular and repeated configurations in the four-dirty dead head."""
    v = Symbol("v")
    receipts = []
    for u0 in (1,2):
        old = [1,1+u0,1+2*u0]
        e = 1 if u0 == 1 else 0
        a0 = old[e]
        c0 = Rational(1,2) if u0 == 1 else 1
        U0 = lambda x: Rational(1,2)*(x if u0 == 1 else 1)
        theta = lambda x: c0*(x-a0)**2-2*c0*(x-a0)-1
        T = Poly((v-old[0])*(v-old[1])*(v-old[2]),v,domain=QQ)
        C = Poly(v**3,v,domain=QQ).rem(T)
        E = Poly(v**3-v**4/4+C.nth(0)*(v-1)+C.nth(1)*(v**2/2-v)
                 +C.nth(2)*(v**3/3-v**2),v,domain=QQ)
        assert gcd(E,Poly(U0(v)*theta(v),v,domain=QQ)).degree()==0
        for unknown in ((e,),(3,),(e,3)):
            linked = len(unknown)==2
            counts = [0,0,0,0]
            cuts = []
            for pi in permutations(range(4),3):
                for kind in "AS":
                    x = old+[v]
                    a,b,c = (x[i] for i in pi)
                    line = Poly(c-2*b+a if kind=="A" else b+c-2*a+2,v,domain=QQ)
                    if line.nth(1):
                        x[3] = -line.nth(0)/line.nth(1)
                    elif line.nth(0):
                        counts[0] += 1
                        continue
                    a,b,c = (x[i] for i in pi)
                    h,g,guards,fourth = head(kind,a-b)
                    r = dict(zip(pi,g))
                    f = {i:U0(x[i]) for i in range(4) if i not in unknown}
                    P = -theta(x[3])
                    guards = (a+1,*guards,*f.values(),
                              *(x[i]-x[j] for i,j in combinations(range(4),2)))
                    if any(z==0 for z in guards) or (linked and P==0):
                        counts[1] += 1
                        continue
                    known = [i for i in pi if i in f]
                    i = known[0]
                    crosses = [f[i]*r[j]-f[j]*r[i] for j in known[1:]]
                    if linked and e in r and 3 in r:
                        crosses += [r[3]-P*r[e]]
                    assert all(not expand(z).has(v) for z in crosses)
                    if any(crosses):
                        counts[2] += 1
                        continue
                    j, = set(range(4)).difference(pi)
                    B,M = fourth(a+1-x[j])
                    if j in f:
                        q = B*r[i]*f[j]-2*h*M*f[i]
                    else:
                        assert linked
                        q = B*P*r[e]-2*h*M if j==3 else B*r[3]-2*h*P*M
                    assert q!=0 and not expand(q).has(v)
                    cuts.append(q)
                    counts[3] += 1
            receipts.append((tuple(counts),tuple(cuts)))
    assert receipts == [
        ((10,21,15,2),(80,80)), ((10,20,18,0),()), ((10,20,18,0),()),
        ((10,20,14,4),(896,-2208,896,-2208)), ((10,20,16,2),(-24,-24)),
        ((10,20,18,0),()),
    ]
    print("Four weighted dirty labels, early-dead lost AP u=1 or 2:",receipts)

if __import__("sys").argv[1:] == ["--lost-forward-ap"]:
    lost_forward_ap()


def repeated_forward_fourth():
    """Regular weighted-dirty chart: a literal repeat involving the sole dead."""
    v = Symbol("v")
    def retain(F,guards):
        for z in guards:
            q = p(z)
            if q.is_zero:
                return p(1)
            while F.degree()>0:
                D = gcd(F,q)
                if D.degree()==0:
                    break
                F = F.exquo(D)
        return F.monic()
    counts = [[0]*5 for _ in range(2)]
    degrees = []
    for af in "AS":
        old = [1,1+u,1+2*u if af=="A" else 3-u]
        hf,f,df,F4 = head(af,u)
        for e,a0 in enumerate(old):
            F,_ = F4(a0)
            F = retain(p(F),(*df,*f,*(x-y for x,y in combinations(old,2))))
            if F.degree()==0:
                continue
            degrees.append(F.degree())
            for dead_old in (False,True):
                cnt = counts[dead_old]
                know = [i for i in range(3) if not dead_old or i!=e]
                for pi in permutations(range(4),3):
                    for ar in "AS":
                        x = old+[v]
                        a,b,c = (x[i] for i in pi)
                        rel = Poly(c-2*b+a if ar=="A" else b+c-2*a+2,v)
                        A = F
                        if rel.nth(1):
                            x[3] = -rel.nth(0)/rel.nth(1)
                        else:
                            A = gcd(A,p(rel.nth(0)))
                        if A.degree()==0:
                            cnt[0] += 1
                            continue
                        a,b,c = (x[i] for i in pi)
                        hr,g,dr,R4 = head(ar,a-b)
                        r = dict(zip(pi,g))
                        A = retain(A,(a+1,*dr,
                                      *(x[i]-x[j] for i,j in combinations(range(4),2)
                                        if not expand(x[i]-x[j]).has(v))))
                        if A.degree()==0:
                            cnt[1] += 1
                            continue
                        shared = [i for i in pi if i in know]
                        i = shared[0]
                        for k in shared[1:]:
                            A = gcd(A,p(f[i]*r[k]-f[k]*r[i]))
                        if A.degree()==0:
                            cnt[2] += 1
                            continue
                        j, = set(range(4)).difference(pi)
                        assert x[3]!=v and j in know
                        B,M = R4(a+1-x[j])
                        A = retain(A,(B,M))
                        if A.degree()==0:
                            cnt[3] += 1
                            continue
                        assert gcd(A,p(B*r[i]*f[j]-2*hr*M*f[i])).degree()==0
                        cnt[4] += 1
    assert degrees==[2,5,3,3,3]
    assert counts==[[54,20,162,0,4],[54,20,60,4,102]]
    print("Regular forward fourth repeats excluded, retained head degrees:",degrees)
    print("Dead fourth / dead old: geometry, guards, common cross, reverse guard/cross:",counts)

if __import__("sys").argv[1:] == ["--regular-forward-repeat"]:
    repeated_forward_fourth()


def _dead_fourth_clean_residue(p):
    inv=lambda a:pow(a%p,-1,p)
    den=lambda j,k:j*inv(k)%p
    def R(A):
        A=[a%p for a in A]
        while A and not A[-1]: A.pop()
        return A
    def ap(A,B):
        n=max(len(A),len(B))
        return R([(A+[0]*(n-len(A)))[i]+(B+[0]*(n-len(B)))[i] for i in range(n)])
    ng=lambda A:R([-a for a in A])
    sc=lambda A,c:R([a*c for a in A])
    def pm(A,B):
        if not A or not B:return []
        C=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B): C[i+j]=(C[i+j]+a*b)%p
        return R(C)
    def div(A,B):
        A=R(A)
        h=inv(B[-1])
        q=[0]*max(0,len(A)-len(B)+1)
        while len(A)>=len(B):
            i=len(A)-len(B)
            q[i]=A[-1]*h%p
            A=ap(A,[0]*i+sc(B,-q[i]))
        return R(q),A
    def det(columns):
        A=[list(v) for v in zip(*columns)]
        n=len(A)
        assert len(columns)==n and all(len(v)==n for v in columns)
        d=1
        for j in range(n):
            i=next((i for i in range(j,n) if A[i][j]),None)
            if i is None: return 0
            if i!=j: A[j],A[i]=A[i],A[j]; d=-d
            d=d*A[j][j]%p
            X=inv(A[j][j]); A[j]=[v*X%p for v in A[j]]
            for i in range(j+1,n):
                X=A[i][j]
                if X: A[i]=[(b-X*a)%p for a,b in zip(A[j],A[i])]
        return d%p
    mu=lambda A:ap([0]+[den(a,i+1) for i,a in enumerate(A)],ng(A))
    def ev(A,x):
        ans=0
        for a in reversed(A): ans=(a+x*ans)%p
        return ans
    roots=[u for u in range(p) if (u**3-3*u*u+1)%p==0]
    assert roots==[11,13,17]
    records=[]
    for u in roots:
        z=(1+2*u)%p;y=(1+u)%p;lam=(z+1)%p
        k=(1+2*u-u*u)%p
        U=ap([inv(2)],sc(pm([-1,1],[-z,1]),den(u-2,2*u)))
        H1=[1-inv(k),inv(k)]
        B=ap(H1,ap([-1-U[1]],sc(ap([0,1],H1),den(-2*U[2],3))))
        m=mu(U); H=mu(m); A=mu([0]+U)
        T=pm(pm([-1,1],[-y,1]),[-z,1])
        eta,e=div(ap(m,ng(pm(B,U))),T)
        assert len(eta)==1 and not e and len(H)==5
        eta=eta[0]
        Q=[]
        for x in (1,y,z):
            L=[1];d=ev(U,x)
            for i in (1,y,z):
                if i!=x: L=pm(L,[-i,1]);d=d*(x-i)%p
            Q=ap(Q,sc(L,den(ev(H,x),d)))
        Z,e=div(ap(pm(B,H),ng(pm(m,Q))),T)
        assert not e and len(Z)<=3
        pad=lambda A:A+[0]*(4-len(A))
        sr=lambda A:div(A,H)[1]
        sm=lambda A,B:sr(pm(A,B))
        def si(A):
            X,Y=H,sr(A); v,w=[],[1]
            while Y:
                Q0,R0=div(X,Y); X,Y=Y,R0;v,w=w,ap(v,ng(sm(Q0,w)))
            if len(X)!=1: raise ArithmeticError(("unit",A,X))
            return sc(v,inv(X[0]))
        def se(P,X):
            f=[]
            for a in reversed(P): f=ap(sm(f,X),[a])
            return f
        s=[0,1]
        V=sm(A,si(m))  # first true reverse clean s selects reverse fourth V
        W=ap([lam],ng(V))
        d=sm(se(m,V),si(se(B,V)))
        f=ap(d,ng(se(U,W)))
        n=ap(sm(se(B,W),d),ng(se(m,W)))
        W0=ap(se(H,W),ng(sm(d,se(Q,W))))
        fD=sm(d,f)
        def polynomial_ring_mul(F,G,ab=ap,mb=sm):
            if not F or not G:return []
            D=[[]]*(len(F)+len(G)-1)
            for i,a in enumerate(F):
                for j,b in enumerate(G):
                    D[i+j]=ab(D[i+j],mb(a,b))
            return D
        def polynomial_ring_add(F,G):
            N=max(len(F),len(G)); F=F+[[]]*(N-len(F)); G=G+[[]]*(N-len(G))
            return [ap(a,b) for a,b in zip(F,G)]
        Bv=[[a] for a in B]; mv=[[a] for a in m]; Zv=[[a] for a in Z]
        # C(v) = m(v)(-f+(W-v-2)n)+d f B(v)
        L0=ap(ng(f),sm(ap(W,[-2]),n))
        C=polynomial_ring_add(polynomial_ring_mul(mv,[L0,ng(n)]),
                              [sc(fD,b) for b in B])
        # P(v)= (R(W)-d Q(W))*eta*m(v)-d f B(v) Z(v)
        P=polynomial_ring_add([sc(W0,eta*a) for a in m],
            [ng(sm(fD,t)) for t in polynomial_ring_mul(Bv,Zv)])
        e5=[]
        for F,k0 in ((C,3),(P,4)):
            for j in range(k0):
                for i in range(4):
                    out=[[]]*j+[sr([0]*i+a) for a in F]
                    assert len(out)<=7
                    out+=[[]]*(7-len(out))
                    e5.append([c for Z0 in out for c in pad(Z0)])
        a5=det(e5)
        def trim2(A):
            A=[sr(x) for x in A]
            while A and not A[-1]: A.pop()
            return A
        def dr(A):
            A=trim2(A); lc=inv(H[-1])
            while len(A)>4:
                j=len(A)-5
                A=trim2(polynomial_ring_add(A,[[]]*j+[sc(A[-1],-a*lc) for a in H]))
            return A
        da=lambda A,B:trim2(polynomial_ring_add(A,B))
        dm=lambda A,B:dr(polynomial_ring_mul(A,B))
        ds=lambda A,s0:trim2([sc(a,s0) for a in A])
        def de(P,X):
            f=[]
            for a in reversed(P): f=da(dm(f,X),[a])
            return f
        vb=[[a] for a in V] # same quartic cotower: forward dead v from first forward clean b
        Rb=da([[-1],[1]],ds(vb,-1))  # b-v-1
        A6=da(ds(de(C,vb),eta),dm(dm(Rb,Rb),de(P,vb)))
        E6=[]
        for j in range(4):
            for i in range(4):
                col=dm([[]]*j+[[0]*i+[1]],A6)
                E6.append([c for Z0 in col+[[]]*(4-len(col)) for c in pad(Z0)])
        a6=det(E6)
        assert a5 and a6
        records.append((u,eta,H[-1],a5,a6))

    return records


def regular_dead_fourth():
    """Regular fresh first four, exactly one dead, literal fourth dead."""
    from sympy import resultant
    X=Symbol("X")
    def mu(A):
        f=Poly(A,X)
        return expand(sum(f.nth(i)*X**(i+1)/Rational(i+1)
                          for i in range(f.degree()+1))-A)
    def model(kind,d):
        h=-2+d+4*d*d-d**3 if kind=="A" else 1
        t=3*d-2 if kind=="A" else 0
        return expand(h*(-2+4*X-X*X)+2*t*(X-1)*(X-1-d))
    def strip(F,guards):
        for g in guards:
            if expand(g).has(v): continue
            h=p(g)
            assert not h.is_zero
            while F.degree()>0:
                d=gcd(F,h)
                if d.degree()==0: break
                F=F.exquo(d)
        return F.monic()
    cubic=p(u**3-3*u*u+1)
    counts=[]
    for af,ar in product("AS",repeat=2):
        C=[0]*4
        hf,f,df,_=head(af,u)
        for pi in permutations(range(4),3):
            x=[1,1+u,1+2*u if af=="A" else 3-u,v]
            a,b,c=(x[i] for i in pi)
            r=expand(c-2*b+a if ar=="A" else b+c-2*a+2)
            if r.coeff(v):
                x[3]=-r.subs(v,0)/r.coeff(v)
                a,b,c=(x[i] for i in pi)
                r=0
            d=a-b
            hr,g,dr,rev=head(ar,d)
            gr=dict(zip(pi,g))
            known=[i for i in pi if i!=3]
            i=known[0]
            j,=set(range(4)).difference(pi)
            V=a+1-x[j]
            guards=[a+1,*df,*dr,*f,*g,*(x[k]-x[l] for k,l in combinations(range(4),2))]
            rows=[r,*[f[i]*gr[k]-f[k]*gr[i] for k in known[1:]]]
            if j!=3:
                B,m=rev(V)
                guards.extend((B,m))
                rows.append(B*gr[i]*f[j]-2*hr*m*f[i])
            if any(expand(g0)==0 for g0 in guards):
                C[0]+=1
                continue
            F=p(0)
            for row in rows: F=gcd(F,p(row))
            assert not F.is_zero
            F=strip(F,guards)
            if F.degree()==0:
                C[1]+=1
                continue
            assert F==cubic and af=="A"
            if ar=="S":
                assert pi in ((2,1,3),(2,3,1))
                U=model(ar,d) # common known multiplier 2*h
                P=mu(mu(U)); Q=mu((X-V)*U)
                assert not Q.has(v) and Poly(P,X).degree()==Poly(Q,X).degree()==4
                assert gcd(F,p(resultant(P,Q,X))).degree()==0
                C[2]+=1
            else:
                assert pi==(2,1,0) and expand(d-u)==0 and expand(a-1-2*u)==0
                assert expand(gr[1]-f[1])==0
                # Under the old cubic the two known end reads coincide.
                assert p(gr[0]-f[0]).rem(cubic).is_zero
                C[3]+=1
        counts.append(C)
    assert counts==[[6,17,0,1],[0,22,2,0],[0,24,0,0],[0,24,0,0]]
    # Verify the symmetric, divided old model used in the residue frames.
    num=u*model("A",u)-(-2+u+4*u*u-u**3)*(u+(u-2)*(X-1)*(X-1-2*u))
    assert all(p(a).rem(cubic).is_zero for a in Poly(num,X).all_coeffs())
    receipts=_dead_fourth_clean_residue(19)
    print("Regular fresh, dead physical fourth, reverse orders (guard, head, first-clean, mirror):",counts)
    print("Mirror mod 19 (old root, eta, quartic lead, dirty-fifth Sylvester, clean-fifth norm):",receipts)


if __import__("sys").argv[1:] == ["--regular-dead-fourth"]:
    regular_dead_fourth()
