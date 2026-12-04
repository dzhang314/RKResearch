from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
        "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K, roots, J, monic, ev, mod
from polynomial import P0,T,ONE


def derivative(f):
    return P0([k*v for k,v in enumerate(f.c) if k])


def resultant(f,g):
    a,b,c=f; d,e,h=g
    return (c*d-a*h)**2-(c*e-b*h)*(b*d-a*e)


def compute(p,e,a):
    P_t=p
    P_2=P0([k*2**j for j,k in enumerate(p.c)])
    I1=J((T*p).c,e)
    I2=J((T**2*p).c,e)
    assert I1 and I2 and I2-a*I1
    l1=2*P_2-4*P_t
    l0=8*P_t-5*P_2
    B=2*a**2*(a-T)*(I2-2*T*I1)
    G=B*T*(l1*a+l0*T)+4*T*a*(I2-a*I1)*(T**3*p(a)-P_t*a**2*(2*T-a))
    f=[P0(-p.c[0]), -p.c[0]-p.c[1]*T, T**3*p.c[3]+P_t]
    g=[4*G-B*(a-2*T)**2*l0, -4*G-B*(a-2*T)**2*l1, G]
    D=resultant(f,g)
    assert D.degree()==18
    guard=T*(T-a)*(2*T-a)*P_t*P_2
    while (z:=D.gcd(guard)).degree()>0:
        D,r=D.div(z)
        assert not r
    can4=P_2+4*P_t
    cubic=P0([c*2**i*(i+2) for i,c in enumerate(p.c)])
    assert D.degree()==11
    for poly in (D,cubic,can4):
        assert poly.gcd(derivative(poly))==ONE
    seq=[D,cubic,can4,T-a]
    assert all(u.gcd(v)==ONE for j,u in enumerate(seq) for v in seq[:j])
    tt=I2/(2*I1)
    assert all(f(tt) for f in [D,cubic,T-a])
    return D/D.c[-1],cubic/cubic.c[-1]


if __name__=="__main__":
    from flint import arb,ctx
    ctx.prec=1024
    vals=mod.complex_roots()
    assert len(vals)==8 and all(n==1 and v.imag.is_zero() for v,n in vals)
    place,=[v.real for v,n in vals if v.real>arb(17)/10 and v.real<arb(18)/10]
    def re(x):return ev([arb(k) for k in x.w.coeffs()],place)
    def sign(x):
        q=re(x)
        assert q>0 or q<0
        return 1 if q>0 else -1
    def variations(xs):return sum(x!=y for x,y in zip(xs,xs[1:]))
    def sturm(g):
        seq=[g,derivative(g)]
        while seq[-1].degree()>0:
            r=-seq[-2].div(seq[-1])[1]
            assert r
            # Divide by a strictly positive scalar; the signed Sturm sequence survives.
            seq.append(r/(sign(r.c[-1])*r.c[-1]))
        right=[sign(f.c[-1]) for f in seq]
        left=[q*(-1)**f.degree() for q,f in zip(right,seq)]
        return variations(left),variations(right)
    rs=sorted(roots,key=lambda r:float(re(r)))
    assert all(re(x)<re(y) for x,y in zip(rs,rs[1:]))
    expected=[[None,9,9,9,9],[11,None,9,9,7],[9,9,None,9,7],[9,9,9,None,5],[7,9,9,7,None]]
    total=0
    for ie,ia in permutations(range(5),2):
        e,a=rs[ie],rs[ia]
        p=P0(monic(r for r in rs if r!=e and r!=a))
        q,cubic=compute(p,e,a)
        xm,xp=sturm(q)
        cm,cp=sturm(cubic)
        n=xm-xp
        assert n==expected[ie][ia] and cm-cp==3
        print("e=%d a=%d: D degrees 18 -> 11 squarefree, Sturm=(%d,%d), %d real;"
              " cubic=(%d,%d), three real; four-site and binary gates clear." %
              (ie+1,ia+1,xm,xp,n,cm,cp))
        total+=n+4
    assert total==250
    print("250 necessary real (e,a,c3) clock triples across all 20 orientations; not tableaux")
