#!/usr/bin/env python3
"""Independent exact arithmetic controls for the two late physical eigenline proofs."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv
direct=argv[1]=='direct'

def Q(*x):return tuple(map(F,x))
def trim(p):
    a=list(p)
    while len(a)>1 and a[-1]==0:a.pop()
    return tuple(a)
def sc(a,z):return trim(t*z for t in a)
def add(a,b):
    n=max(len(a),len(b))
    a=list(a)+[F(0)]*(n-len(a));b=list(b)+[F(0)]*(n-len(b))
    return trim(x+y for x,y in zip(a,b))
def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return trim(out)
def J(p):return (F(0),)+tuple(a/(i+1) for i,a in enumerate(p))
def ev(p,x):return sum((a*x**i for i,a in enumerate(p)),F(0))
def hull(*x):
    p=Q(1)
    for z in x:p=mul(p,Q(-z,1))
    return p
def solve3(A,b):
    M=[[F(v) for v in r]+[F(y)] for r,y in zip(A,b)]
    for i in range(len(M)):
        j=next(j for j in range(i,len(M)) if M[j][i])
        M[i],M[j]=M[j],M[i]
        d=M[i][i];M[i]=[x/d for x in M[i]]
        for j in range(len(M)):
            if j!=i:
                z=M[j][i];M[j]=[x-z*y for x,y in zip(M[j],M[i])]
    return tuple(r[-1] for r in M)
def interp(xs,ys):
    if not direct:return trim(solve3([[x**i for i in range(len(xs))] for x in xs],ys))
    q=Q(0)
    for x,y in zip(xs,ys):
        u=hull(*(t for t in xs if t!=x));q=add(q,sc(u,y/ev(u,x)))
    return q
def deriv(p):return trim(x*i for i,x in enumerate(p) if i)
def rem(p,q):
    while len(p)>=len(q) and any(p):
        p=add(p,sc((F(0),)*(len(p)-len(q))+q,-p[-1]/q[-1]))
    return p
def gcd(p,q):
    while any(q):p,q=q,rem(p,q)
    return sc(p,1/p[-1])
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def det3(r):
    (a,b,c),(d,e,f),(g,h,i)=r
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def bary(nodes):
    cand=tuple(1/prod(x-y for y in nodes if x!=y) for x in nodes)
    if direct:
        # Actual (n−1)-moment Vandermonde with the last weight fixed separately.
        rows=[[x**j for x in nodes[:-1]] for j in range(len(nodes)-1)]
        b=[-cand[-1]*nodes[-1]**j for j in range(len(nodes)-1)]
        w=solve3(rows,b)+(cand[-1],)
    else:
        hd=deriv(hull(*nodes));w=tuple(1/ev(hd,x) for x in nodes)
    assert w==cand and all(w)
    assert all(dot(w,(x**j for x in nodes))==0 for j in range(len(nodes)-1))
    return w

triples=coef_checks=quads=terminal=0
for a,b in product(map(F,('-2','-1/3','1/6','1/3','2/3','1')),
                   map(F,('-3/2','-1/2','1/5','2/5','4/9','1','2'))):
    d=a*a+b*b-4*a*b
    if not d or a==b:continue
    c=-a*b*(a+b)/d
    if c in {0,a,b}:continue
    s,x=F(7,10),F(-4,5)
    if len({0,a,b,c,s,x})!=6:continue
    p4=hull(0,a,b,c)
    phi=J(hull(0,a,b));psi=J(phi)
    L=interp((a,b,c),tuple(ev(psi,x)/ev(phi,x) for x in (a,b,c)))
    assert len(L)<=2
    l0,l1=(L+(F(0),))[:2]
    eps=l0/(2*c)
    assert l0 and eps and c and eps==F(1,20)-l1/4
    assert eps==d/(10*(2*b-a)*(2*a-b))
    assert eps!=F(-1,10) and a*a+b*b-a*b>0
    assert add(psi,sc(mul(L,phi),-1))==sc(mul(Q(0,1),p4),eps)
    for al in (F(-2),F(0),F(1),F(-1,4),F(3,5),F(5,3)):
        Fp=add(phi,sc(p4,al))
        LL=add(sc(L,1-al),sc(Q(-c,1),al))
        Tp=add(add(Q(0,(1-al)*eps),sc(L,-al*(1-al))),sc(Q(-c,1),-al*al))
        assert add(J(Fp),sc(mul(Fp,LL),-1))==mul(p4,Tp)
        coef_checks+=1
    # Independent no-common-root checks on the constant and slope in alpha.
    const=Q(0,-l0,l0+c)
    slope=Q(eps,-eps-l1,l1-1)
    if direct:
        cand=(F(0),l0/(l0+c)) if l0+c else (F(0),)
        assert all(ev(slope,z)!=0 for z in cand)
    else:assert gcd(const,slope)==Q(1)
    triples+=1
    nodes=(F(0),a,b,c,s,x)
    w=bary(nodes)
    for al,ax,gain in ((F(-4),F(1,3),F(-1)),(F(3,7),F(3,7),F(1,5)),
                       (F(0),F(1),F(-7,3)),(F(1),F(0),F(1))):
        ww=tuple(gain*t for t in w)
        profile=[ev(phi,t) for t in nodes]
        profile[-2]+=al*ev(p4,s); profile[-1]+=ax*ev(p4,x)
        val=dot(ww,profile)
        assert val==gain*(al-ax)/(s-x)
        assert (val==0)==(al==ax)
        quads+=1
    base=nodes[:-1]
    assert len(set(base))==5
    # Physical repeated terminal: its two weighted entries must not be identified.
    b13,b19=F(-3,7),F(1,56)
    bs=[b13,b19,F(-2),F(3),F(4),F(-5)]
    yin=(F(0),)+base
    assigned=[F(5),-b13*5/b19,F(0),F(0),F(0),F(0)]
    assert all(dot((B*h for B,h in zip(bs,assigned)),(y**i for y in yin))==0 for i in range(5))
    wp=[F(-2,9)]+[F(0)]*5
    assert dot((B*h for B,h in zip(bs,assigned)),wp)==b13*assigned[0]*wp[0]!=0
    mat=[[y**j for y in base] for j in range(5)]
    assert solve3(mat,[F(0)]*5)==Q(0,0,0,0,0)
    terminal+=1

# The exceptional linear degenerations must not depend on a rational a,b sample.
for c in map(F,('-2','5/7','1')):
    eps=F(-1,2); l0=2*eps*c; l1=F(1,5)-4*eps
    const=Q(0,-l0,l0+c); slope=Q(eps,-eps-l1,l1-1)
    assert len(trim(const))==2 and gcd(trim(const),slope)==Q(1)
    eps=F(-1,10); l0=2*eps*c; l1=F(1,5)-4*eps
    assert gcd(Q(0,-l0,l0+c),Q(eps,-eps-l1,l1-1))==Q(F(1,4),1)

kernel=ng=nl=0
for u,gain in product(((2,-3,5,0),(-4,1,-2,0),(1,3,5,7),(-2,-4,1,5)),
                      (F(-3),F(1,4),F(4))):
    u=Q(*u)
    d=tuple(gain*x for x in bary(u))
    assert all(dot(d,(x**j for x in u))==0 for j in range(3))
    if u[-1]==0:
        b=Q(0,0,0,F(1,3));ng+=1
    else:
        b=tuple(F(-2)*D/U for D,U in zip(d,u));nl+=1
    assert sum(b)!=0 and dot(b,u)==0 and dot(b,(x*x for x in u))==0
    Z=tuple(t*(t-u[0]) for t in u)
    assert Z[0]==0 and Z[1]!=0 and dot(d,Z)==0 and dot(b,Z)==0
    M=(d,b,Q(1,0,0,0))
    if direct:
        # Find the three retained actual directions and solve the constrained kernel.
        ii=next(i for i in range(1,4) if Z[i])
        IDs=[i for i in range(4) if i!=ii]
        q=solve3([[r[i] for i in IDs] for r in M],[-r[ii]*Z[ii] for r in M])
        assert q==tuple(Z[i] for i in IDs)
    else:
        assert any(det3(tuple(tuple(r[i] for i in range(4) if i!=j) for r in M)) for j in range(4))
    kernel+=1

print(f"exact three-debut affine fits and no-common-root controls = {triples}; factor expansions = {coef_checks}")
print(f"signed six-pool common-alpha tests = {quads}; five-pool physical terminal-repeat tests = {terminal}")
print(f"four-raw eigenline kernel controls = {kernel} ({ng} ghost, {nl} fully live)")
print("Original j=12/j=13 eigenlines only; earlier placements and stage bound unchanged.")
