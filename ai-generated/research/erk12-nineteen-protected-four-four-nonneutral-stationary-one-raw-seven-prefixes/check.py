"""Exact three-way reconstruction. TaQ via real signed polynomial remainder sequences."""
from pathlib import Path
from itertools import permutations
import sys

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base / "erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-cubic-spectrum"))
from replay import K, roots, J, monic, ev, mod, P0, T, ONE, compute, derivative
from flint import arb, ctx

ctx.prec=1024
places=mod.complex_roots()
assert len(places)==8 and all(m==1 and z.imag.is_zero() for z,m in places)
place,=[z.real for z,m in places if z.real>arb(17)/10 and z.real<arb(18)/10]


def re(x):
    return ev([arb(u) for u in x.w.coeffs()], place)


def sign(x):
    v=re(x)
    assert v>0 or v<0
    return 1 if v>0 else -1


def index(f,numerator):
    numerator=numerator.div(f)[1]
    assert numerator
    seq=[f,numerator]
    while seq[-1].degree()>0:
        r=-seq[-2].div(seq[-1])[1]
        assert r
        seq.append(r/(sign(r.c[-1])*r.c[-1]))
    right=[sign(q.c[-1]) for q in seq]
    left=[s*(-1)**q.degree() for s,q in zip(right,seq)]
    def var(j):return sum(u!=v for u,v in zip(j,j[1:]))
    return var(left)-var(right)


def coprime_each(f, items):
    assert all(f.gcd(g.div(f)[1])==ONE for g in items)


def ordinary(p,e,a):
    Q,C=compute(p,e,a)
    I1=J((T*p).c,e)
    I2=J((T*T*p).c,e)
    P2=P0([v*2**i for i,v in enumerate(p.c)])
    l1=2*P2-4*p
    l0=8*p-5*P2
    B=2*a**2*(a-T)*(I2-2*T*I1)
    G=B*T*(l1*a+l0*T)+4*T*a*(I2-a*I1)*(T**3*p(a)-p*a**2*(2*T-a))
    h0,h1,h2=P0(-p.c[0]),-p.c[0]-p.c[1]*T,T**3*p.c[3]+p
    g0,g1,g2=4*G-B*(a-2*T)**2*l0,-4*G-B*(a-2*T)**2*l1,G
    n=h0*g2-h2*g0
    d=h2*g1-h1*g2
    coprime_each(Q,(h2,d))
    collision=Q.gcd(T*n-a*d)
    assert collision.degree()==3
    Q,rm=Q.div(collision)
    assert not rm and Q.degree()==8
    coprime_each(Q,(n,n-d,n-2*d,T*n-a*d))
    assert not (h2*n*n+h1*n*d+h0*d*d).div(Q)[1]
    assert not (g2*n*n+g1*n*d+g0*d*d).div(Q)[1]
    dd=h1*h1-4*h0*h2
    coprime_each(C,(h2,dd,h0+h1+h2,h0+2*h1+4*h2,
                    h0*T*T+h1*a*T+h2*a*a,p,P2))
    dc=derivative(C)
    assert index(C,dc)==3
    query=index(C,dc*dd)
    assert query in (-3,-1,1,3)
    return (3+query)//2,index(Q,derivative(Q))


def stage_three(p,e,a):
    I1=J((T*p).c,e)
    I2=J((T*T*p).c,e)
    dp=derivative(p)
    p2=p(2*a)
    assert p2 and I2-2*a*I1
    K0=-2-a*dp(2*a)/p2
    K1=2*(I2-a*I1)/(I2-2*a*I1)
    assert K0+K1
    b=(2*K0+1+K1)/(K0+K1)
    assert b!=0 and b!=1 and b!=2
    m=p(a*b)/(b*b*(2-b))
    assert m and m!=p(a) and m!=-a**3 and p2+4*m
    H=P0([v*a**i for i,v in enumerate(p.c)])-m*T*T*(2-T)
    L,rm=H.div(T-b)
    assert not rm and L.degree()==2
    L=L/L.c[-1]
    assert L(b) and all(L(K(s)) for s in (0,1,2))
    disc=L.c[1]**2-4*L.c[0]
    return int(sign(disc)>0)


ranks=sorted(roots,key=lambda z:float(re(z)))
assert all(re(i)<re(j) for i,j in zip(ranks,ranks[1:]))
tot=[0,0,0]
for ie,ia in permutations(range(5),2):
    e,a=ranks[ie],ranks[ia]
    p=P0(monic(r for r in ranks if r!=e and r!=a))
    d,s=ordinary(p,e,a)
    at=stage_three(p,e,a)
    for i,n in enumerate((s,d,at)):tot[i]+=n
    print("e=%d a=%d: octic real=%d, derivative-cubic positive discriminants=%d, "
          "first a-raw at 3 positive discriminant=%d; %d normalized ordered prefixes." %
          (ie+1,ia+1,s,d,at,2*(s+d+at)))
assert tot==[126,50,10]
print("All 20 root orders. Prefix counts 252 + 100 + 20 = 372; not tableaux.")
