"""Exact split-place checks for the rank-sixteen six-label Lobatto case."""
from sympy import symbols, Poly
from itertools import permutations
from math import prod

p=181
x=symbols('x')
def D(t): return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
rt=[i for i in range(p) if D(i)%p==0]
assert rt==[52,81,91,101,130]
def P(f): return Poly(f,x,modulus=p)
def F(r,t): return -24*t**5+(30*r+45)*t**4-(60*r+20)*t**3+30*r*t*t
def H(r,t): return -4*t**6+(6*r+9)*t**5-(15*r+5)*t**4+10*r*t**3
def derivative(a,b,c,d):
    return 2*(a-b)*(a-c)*(a-d)+2*a*(a-c)*(a-d)+a*(a-b)*(2*a-c-d)
def secant(a,b,c,d):
    return b*(6*b*b-15*a*b+10*a*a)*(c-a)*(d-a)+a**3*(c-b)*(d-b)
def cyc(a,b,c):
    def f(t): return -24*t**3+(30*b+45*a)*t*t-(60*a*b+20*a*a)*t+30*a*a*b
    return f(a)*(b-c)**2+f(b)*(a-c)**2+f(c)*(a-b)**2
assert prod(secant(*v) for v in permutations(rt,4))%p==108
assert prod(cyc(*v) for v in permutations(rt,3))%p==145
assert prod(2*c-a for a,c in permutations(rt,2))%p==10
assert prod(15*b-7*c for b,c in permutations(rt,2))%p==175
for b,c,d in permutations(rt,3):
    f=P(derivative(x,b,c,d))
    assert f.degree()==3 and f.gcd(P(secant(x,b,c,d))).degree()==0
for a,c,d in permutations(rt,3):
    f=P(derivative(x,a,c,d))
    assert f.degree()==3 and f.gcd(P(secant(a,x,c,d))).degree()==0
for v,w in permutations(rt,2):
    q=P(3*x*x-2*(v+w)*x+v*w)
    assert all(q.gcd(P(z)).degree()==0 for z in (cyc(x,v,w),cyc(v,x,w),cyc(v,w,x)))
def det(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
for first_unknown,expected in ((True,3),(False,5)):
    vals=[]
    for a,b,d in permutations(rt,3):
        # If first is unknown, a on this line is the proper third clock.
        scale=2*a if first_unknown else a
        inv=pow(scale,-1,p)
        rr=b*inv%p
        ss=pow(2,-1,p)
        dd=d*inv%p
        reads=[rr,ss,dd] if first_unknown else [1,rr,dd]
        vals.append(det([[F(rr,t),t*F(rr,t),H(rr,t)] for t in reads]))
    assert prod(vals)%p==expected
print('PASS: both local-marker statuses and all first-four branches')


def two_escape_five_critical():
    """Extra first-five checks for the exact-five two-escape proper pole."""
    from sympy import Rational, cancel, expand, factor, rem, resultant

    a,r,u,w=symbols('a r u w')
    L=18*r**3-39*r**2+25*r-3
    assert Poly(L,r,modulus=13).is_irreducible
    assert L.subs(r,Rational(7,30))==Rational(352,375)
    t=(1,r,Rational(1,2))
    assert factor(det([[F(r,y),y*F(r,y),H(r,y)] for y in t])
                  +5*r**3*(r-1)*(2*r-1)*L/16)==0
    R=108*r**4-324*r**3+279*r**2-18*r-5
    assert factor(resultant(F(r,x)/x**2,H(r,x)/x**3,x)+200*r*R)==0
    assert rem(R,L,r)==-66*r**2+125*r-20

    def F0(t): return t*D(t)
    def k(r): return r**3*(6*r*r-15*r+10)
    assert factor(F(Rational(7,30),x)+x*x*(2*x-1)**2*(6*x-7))==0
    r0=7*pow(30,-1,p)%p
    assert prod(3*d-7*c for c,d in permutations(rt,2))%p==38
    assert prod((F0(2*r0*c)*(2*c-d)-k(r0)*F0(2*c)*(2*r0*c-d))%p
                for c,d in permutations(rt,2))%p==97

    def N(t): return t*(24*t*t-45*t*a+20*a*a)
    def den(t): return 30*a*(t-a)**2
    def C(u,w):
        return (20*a**4-45*(u+w)*a**3+(24*u*u+94*u*w+24*w*w)*a*a
                -48*u*w*(u+w)*a+24*u*u*w*w)
    assert expand(N(u)*den(w)-N(w)*den(u)-30*a*(u-w)*C(u,w))==0
    assert C(u,w).subs(a,0)==24*u*u*w*w
    assert factor(C(u,w).subs(a,u)+u**3*(u-w))==0
    gamma=30*r-7
    M=Poly(cancel(((2*r-1)*k(r)*gamma*F0(a)-gamma*F0(r*a)
                    +32*(1-r)*k(r)*F0(a/2))/(a*r*(r-1)*(2*r-1))),r,a,domain='ZZ')
    assert M.degree_list()==(4,5)
    def A(f): return Poly(f,a,modulus=p)
    res=[]
    for i,u in enumerate(rt):
        for w in rt[i+1:]:
            C0=A(C(u,w)); D0=A(den(u))
            assert C0.degree()==4 and C0.gcd(D0).degree()==0
            rr=(A(N(u))*D0.invert(C0)).rem(C0)
            U=A(0)
            for j in range(4,-1,-1):
                col=A(sum(c*a**ell for (i_r,ell),c in M.terms() if i_r==j))
                U=(U*rr+col).rem(C0)
            res.append(int(C0.resultant(U))%p)
    assert res==[5,160,177,3,37,154,116,39,121,57] and prod(res)%p==168
    print('PASS: exact-five proper two-escape critical prefix (38, 97, 168)')


if '--two-escape-five-critical' in __import__('sys').argv[1:]:
    two_escape_five_critical()
