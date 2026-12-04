from itertools import combinations, permutations
from math import comb, isqrt
import sys


class E:
    # Quotient by T^2 + B*T + C. When testing a linear role only
    # elements of the base field occur; the same representation works.
    p = 1
    B = C = 0

    def __init__(self,x=0,y=0):
        self.x,self.y=x%self.p,y%self.p

    def __add__(a,b):
        if not isinstance(b,E):
            b=E(b)
        return E(a.x+b.x,a.y+b.y)

    __radd__=__add__

    def __neg__(a):
        return E(-a.x,-a.y)

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        if not isinstance(b,E):
            return E(a.x*b,a.y*b)
        yy=a.y*b.y
        return E(a.x*b.x-a.C*yy,a.x*b.y+a.y*b.x-a.B*yy)

    __rmul__=__mul__

    def __pow__(a,n):
        z=E(1)
        for _ in range(n):
            z=z*a
        return z

    def norm(a):
        return (a.x*(a.x-a.B*a.y)+a.C*a.y*a.y)%a.p

    def unit(a,mode):
        if mode=="standard":
            return bool(a.norm())
        if not a.y:
            return bool(a.x)
        r=-a.x*pow(a.y,-1,a.p)%a.p
        return bool((r*r+a.B*r+a.C)%a.p)

    def inv(a):
        h=pow(a.norm(),-1,a.p)
        return E((a.x-a.B*a.y)*h,-a.y*h)


def check(a,b,c,d,mode):
    sites=(a,b,c,d)
    assert all(z.unit(mode) for z in sites)
    assert all((z-w).unit(mode) for z,w in combinations(sites,2))
    def J(z,k):
        return sum(co*z**(i+k+1)*pow(i+k+1,-1,E.p)
                   for i,co in enumerate((a*b,-a-b,E(1))))
    def P(z):
        return J(z,1)-c*J(z,0)
    def R(z):
        return J(z,2)-c*J(z,1)
    u,v,w=(J(z,0) for z in (a,b,c))
    assert all(z.unit(mode) for z in (u,v,w))
    G=2*a*b*(a+b)+c*(a*a+b*b-6*a*b)
    assert G.x==G.y==0
    if mode=="standard":
        A=(d-b)*P(a)*v-(d-a)*P(b)*u
        Q=(b-c)*(d-b)*(d-c)*R(a)*v*w-(a-c)*(d-a)*(d-c)*R(b)*u*w+(a-b)*(d-a)*(d-b)*R(c)*u*v
        H=R(d)*A*(a-c)*(b-c)*w-P(d)*Q
    else:
        # Divided differences of the actual linear and quadratic
        # interpolants over the whole quotient algebra.
        ap,bp=P(a)*u.inv(),P(b)*v.inv()
        Ap=ap+(d-a)*(bp-ap)*(b-a).inv()
        aq,bq,cq=R(a)*u.inv(),R(b)*v.inv(),R(c)*w.inv()
        first=(bq-aq)*(b-a).inv()
        second=((cq-bq)*(c-b).inv()-first)*(c-a).inv()
        Bp=aq+(d-a)*first+(d-a)*(d-b)*second
        H=R(d)*Ap-P(d)*Bp
    assert H.unit(mode)


def residues(mode):
    if mode=="standard":
        E.p=673
        expected=[122,129,309,337,365,545,552]
    else:
        assert mode=="direct"
        E.p=2819
        expected=[492,824,1107,1410,1713,1996,2328]
    p=E.p
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1)) and L[-1]%p
    assert all(p%j for j in (2,3,4,5))
    ev=lambda f,x:sum(q*pow(x,i,p) for i,q in enumerate(f))%p
    roots=[z for z in range(p) if ev(L,z)==0]
    assert roots==expected and len(roots)==7 and 0 not in roots
    assert all(ev([i*L[i] for i in range(1,8)],z) for z in roots)
    counts=[0,0]
    E.B=E.C=0
    for a,b in combinations(roots,2):
        lead=6*a*b-a*a-b*b
        assert lead%p
        c=2*a*b*(a+b)*pow(lead,-1,p)%p
        for d in roots:
            if d in (a,b):
                continue
            check(E(a),E(b),E(c),E(d),mode)
            counts[0]+=1
    for b,c,d in permutations(roots,3):
        lead=2*b+c
        assert lead%p
        inv=pow(lead,-1,p)
        E.B,E.C=(2*b*b-6*b*c)*inv%p,b*b*c*inv%p
        check(E(0,1),E(b),E(c),E(d),mode)
        counts[1]+=1
    assert counts == [105,210]


if __name__ == "__main__":
    mode,=sys.argv[1:]
    residues(mode)
    print("fourth comparison units: 105 linear and 210 entire quadratic-algebra roles pass")
