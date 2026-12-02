#!/usr/bin/env python3
"""Exact arithmetic for the original three-exterior chronological proof."""
from fractions import Fraction as Q
from itertools import permutations, product
from sys import argv

direct = argv[1] == "direct"
X = (Q(0), Q(1))
one = (Q(1),)

def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    k = max(len(a),len(b))
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(k))

def scale(a,s):
    return trim(x*s for x in a)

def sub(a,b):
    return add(a,scale(b,-1))

def mul(*args):
    a = one
    for b in args:
        p = [Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                p[i+j] += x*y
        a = trim(p)
    return a

def evaluate(a,t):
    if direct:
        return sum((v*t**j for j,v in enumerate(a)),Q(0))
    r = Q(0)
    for z in a[::-1]:
        r = r*t+z
    return r

def J(a):
    return (Q(0),)+tuple(Q(z)/(j+1) for j,z in enumerate(a))

def hull(xs):
    return mul(*[(-x,Q(1)) for x in xs])

def fit(xs,fs):
    n = len(xs)
    if not direct:
        out = (Q(0),)
        for j,u in enumerate(fs):
            p = hull(xs[:j]+xs[j+1:])
            out = add(out,scale(p,u/evaluate(p,xs[j])))
        return out
    M = [[t**j for j in range(n)]+[u] for t,u in zip(xs,fs)]
    for j in range(n):
        i = next(i for i in range(j,n) if M[i][j])
        M[i],M[j] = M[j],M[i]
        k = M[j][j]
        M[j] = [z/k for z in M[j]]
        for i in range(n):
            if i != j:
                k = M[i][j]
                M[i] = [z-k*w for z,w in zip(M[i],M[j])]
    return trim(row[-1] for row in M)

def det(M):
    M=[r[:] for r in M]; n=len(M)
    if direct:
        ans=Q(0)
        for k in permutations(range(n)):
            d=Q((-1)**sum(k[i]>k[j] for i in range(n) for j in range(i+1,n)))
            for i,j in enumerate(k):d*=M[i][j]
            ans+=d
        return ans
    ans=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return Q(0)
        if i!=j:ans=-ans; M[j],M[i]=M[i],M[j]
        a=M[j][j]; ans*=a
        for i in range(j+1,n):
            c=M[i][j]/a; M[i]=[x-c*y for x,y in zip(M[i],M[j])]
    return ans

ps = [tuple(Q(int(i==j)) for i in range(j+1)) for j in range(7)]
ps += [(Q(1),Q(-7,5),Q(2,3),Q(5),Q(1,3)),(Q(5),0,Q(1,8),0,Q(2,3),Q(7,12))]
for p in ps:
    comm = sub(mul(X,J(p)),J(mul(X,p)))
    if direct:
        for t in [Q(j,3) for j in range(-6,7)]:
            wanted = sum((v*t**(j+2)/((j+1)*(j+2)) for j,v in enumerate(p)),Q(0))
            assert evaluate(comm,t) == wanted
    else:
        assert comm == J(J(p))
print(f"{len(ps)} exact ordinary primitive commutations; input degrees 0 through 6")

controls = []
n = 0
for b0 in (Q(3,4),Q(4,3),Q(2,3),Q(-1,3),Q(-2),Q(5,2),Q(7,4),Q(8,3)):
    a0 = Q(1)
    c0 = -a0*b0*(a0+b0)/(a0*a0+b0*b0-4*a0*b0)
    if not c0:
        continue
    a,b,c = a0/c0,b0/c0,Q(1)
    if len({Q(0),a,b,c}) != 4:
        continue
    S = a+b
    assert a*b == S*S/(6-S)
    U = hull([a,b,c])
    p = mul(X,U)
    phi = J(hull([Q(0),a,b]))
    psi = J(phi)
    knots=[a,b,c]
    if any(not evaluate(phi,t) for t in knots):
        continue
    ell = fit(knots,[evaluate(psi,t)/evaluate(phi,t) for t in knots])
    eps = ell[0]/2
    assert ell == (-S/(5*(2*S-3)),(4*S-3)/(5*(2*S-3)))
    assert sub(psi,mul(ell,phi)) == scale(mul(X,p),eps)
    assert J(p) == sub(mul((-c,Q(1)),phi),psi)
    for A in (Q(-5,3),Q(-1,2),Q(1,3),Q(1,7),Q(3,2),Q(5,3),Q(-1,7)):
        delta = (4*A+1)*((3*S-6)*A+S)
        if not delta:
            continue
        s = 2*A*((9*S-15)*A+S)/delta
        E = 6*A*(S-1)+S
        if s in (0,a,b,c):
            continue
        tA = sub(sub(scale(X,(1-A)*eps),scale(ell,A*(1-A))),scale((-c,Q(1)),A*A))
        assert len(tA)==2 and tA[1] == -delta/(10*(2*S-3)) and evaluate(tA,s)==0
        assert s-c == (A-1)*E/delta and A not in (0,1)
        fs = evaluate(phi,s)+A*evaluate(p,s)
        if not fs:
            continue
        ds = (evaluate(J(p),s)-fs*(s-c-evaluate(ell,s)))/evaluate(p,s)
        assert ds == A*E/delta and ds == -A*(s-c)/(1-A) and ds
        x=s+ds
        assert x==3*A*((8*S-12)*A+S)/delta
        if x in (0,a,b,c,s):
            continue
        d=(1-A)*evaluate(ell,x)+A*(x-c)
        if not d:
            continue
        B=(1-A)*eps*x/d
        fx=evaluate(phi,x)+B*evaluate(p,x)
        if not fx:
            continue
        assert B!=A
        # Ordinary degree-four model on the first exterior, with its zero
        # diagonal and with whatever signed ratio the shared column requires.
        lpx=evaluate(J(p),x)-fx*(x-c-evaluate(ell,x))
        lhx=-evaluate(psi,x)+fx*evaluate(ell,x)
        assert lpx and lhx==A*lpx
        # Independent weighted 4-contact cubic and first 3-contact e advance.
        four=[a,b,c,x]
        ws=[Q(-7,3),Q(5,2),Q(11,7),Q(-2,3)]
        assert fit(four,[j/w for j,w in zip((0,0,0,0),ws)])==(Q(0),)
        fitted=fit(four,[j/w for j,w in zip((0,0,0,ws[3]*evaluate(U,x)),ws)])
        assert fitted==U
        # Independently compare its weighted Vandermonde determinant.
        expected=Q(1)
        for i in range(4):
            expected*=ws[i]
            for j in range(i):
                expected*=four[i]-four[j]
        WM=[[w*t**j for j in range(4)] for w,t in zip(ws,four)]
        assert expected and det(WM)==expected
        n+=1
        controls.append((a,b,c,s,x,A,B,fs,fx,ds,lpx,p,phi,psi,ell,tA,U))
assert n>15
print(f"{n} exact signed controls: affine source, physical first diagonal/clock, and weighted four-point cubic")

def ae(a,i,j):
    return a[i][j]

def mv(M,v):
    return [sum((a*b for a,b in zip(row,v)),Q(0)) for row in M]

def mm(M,N):
    return [mv(list(zip(*N)),row) for row in M]

def diff(M,N):
    return [[a-b for a,b in zip(u,v)] for u,v in zip(M,N)]

def vd(u,v):
    return [a-b for a,b in zip(u,v)]

def run_variant(sample,variant):
    a,b,c,s,x,A,B,fs,fx,ds,lpx,p,phi,psi,ell,tA,U=sample
    bvec=[Q(1,56),Q(-7,5),Q(2,3),Q(-3,7),Q(13,11),Q(-11,13),Q(9,5),Q(-2,7)]
    y=Q(0) if variant==1 else next(t for t in (Q(-3,5),Q(7,4),Q(17,13)) if t not in (a,b,c,s,x))
    v=Q(0) if variant==2 else next(t for t in (Q(-7,13),Q(-2,17),Q(101,19)) if t not in (a,b,c,s,x,y))
    ts=[Q(0),a,b,c,s,x,y,v]
    assert len(set(ts))==8-(variant>0)
    ps0,px,py=[evaluate(p,t) for t in (s,x,y)]
    txs=lpx/ps0
    # normalized coefficients (later conjugated by the signed physical beta).
    k=txs/(fx*evaluate(U,x))
    fs_y=[Q(7,13)] if variant==1 else [evaluate(phi,y)+B*py,evaluate(phi,y)+A*py,Q(9,17)]
    full=0
    late=0
    for fy,dy,tyx in product(fs_y,(Q(0),Q(-2,3),Q(1,5)),(Q(0),Q(3,5),Q(-7,19))):
        if not fy: continue
        tys=k*fy*evaluate(U,y)
        assert tys
        f=[Q(0),evaluate(phi,a),evaluate(phi,b),evaluate(phi,c),fs,fx,fy,Q(-7,19)]
        # Literal terminal, actual exterior (possibly inverse 0), independent e'.
        rv=[w*z for w,z in zip(bvec,f)]
        ev=[0,0,0,0,Q(5,17),0,0,0]
        L=[[Q(0) for j in ts] for i in ts]
        for i in range(1,8):
            for j in range(i):
                L[i][j]=Q(3*i-2*j,7)*bvec[i]/bvec[j]
        L[4][4]=ds
        L[5][5]=Q(0); L[5][4]=txs*bvec[5]/bvec[4]
        L[6][6]=dy; L[6][5]=tyx*bvec[6]/bvec[5]; L[6][4]=tys*bvec[6]/bvec[4]
        P=[w*evaluate(p,t) for w,t in zip(bvec,ts)]
        H=[w*(ff-evaluate(phi,t)) for w,ff,t in zip(bvec,f,ts)]
        G=vd(H,[A*z for z in P])
        assert G[:5]==[0]*5 and G[5]
        if direct:
            Y=[[t if i==j else Q(0) for j in range(8)] for i,t in enumerate(ts)]
            L2=mm(L,L); L3=mm(L,L2)
            C=diff(mm(Y,L),mm(L,Y))
            Lg=mv(L,G); L2g=mv(L2,G); L3g=mv(L3,G)
            Cg=mv(C,G); Clg=mv(C,Lg)
            L2p=mv(L2,P); Cp=mv(C,P)
        else:
            def adv(u):
                return [sum((ae(L,i,j)*u[j] for j in range(i+1)),Q(0)) for i in range(8)]
            def comm(u):
                return [sum(((ts[i]-ts[j])*ae(L,i,j)*u[j] for j in range(i)),Q(0)) for i in range(8)]
            Lg=adv(G); L2g=adv(Lg); L3g=adv(L2g)
            Cg=comm(G); Clg=comm(Lg)
            L2p=adv(adv(P)); Cp=comm(P)
        assert Lg[:6]==[0]*6
        assert L2p[5]==Cp[5]==(x-s)*L[5][4]*P[4]
        Le=mv(L,ev)
        assert Le[5]/(rv[5]*evaluate(U,x))==Le[6]/(rv[6]*evaluate(U,y))!=0
        assert Clg[6]==0 and L3g[6]==dy*dy*Lg[6]
        assert L2g[6]==dy*Lg[6] and Cg[6]==(y-x)*L[6][5]*G[5]
        if not G[6]:
            target=-P[6]*evaluate(tA,y)
            assert target
        else:
            target=None
        if variant==1:
            assert ts[0]==ts[6] and P[0]==P[6]==rv[0]==0 and G[6]==rv[6] !=0
        if variant==2:
            assert ts[0]==ts[7] and P[0]==P[7]==rv[0]==0 and G[7]==rv[7] !=0
        if Clg[6]==L3g[6] and Cg[6]==L2g[6]:
            assert L[6][5]==0
            if dy:
                assert Lg[6]==G[6]==0 and target
            else:
                assert Cp[6]-L2p[6]==(y-x)*L[6][4]*P[4]!=0
            late+=1
        full+=1
    assert full and late
    return full,late

totals=[]
for variant in range(3):
    tot=[0,0]
    for sample in controls[:3]:
        report=run_variant(sample,variant)
        tot=[a+b for a,b in zip(tot,report)]
    totals.append(tuple(tot))
assert len(totals)==3
print(f"{totals}: all-distinct, actual raw12 inverse zero, actual later raw11 inverse zero")
print("Each late control pays genuine prefix identities or exits at a named inconsistent read.")
