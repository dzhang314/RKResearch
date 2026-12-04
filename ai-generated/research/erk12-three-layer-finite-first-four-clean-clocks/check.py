"""Exact stage-ten projective reduction. Requires SymPy and python-flint."""
from sympy import (
    symbols, Rational, Poly, expand, factor, cancel, fraction, integrate,
    resultant, pdiv, gcd, factor_list
)
from flint import fmpq_poly as QPoly, fmpq, nmod_poly

y,r,s = symbols('y r s')
half = Rational(1,2)
H = y*(y-1)*(y-r)
D = (4-2*r)*y**2-3*y+r
M = y**3*(6*y**2-15*y+10)
R = r**3*(6*r**2-15*r+10)
A = H*D
B = H*(y-half)*(y-s)
C = -M+30*(s-r)/(r-1)*H*(y-half)
P = (6*r**2-4*r-4)*s**2+(-18*r**3+29*r**2-14*r+5)*s+18*r**3-33*r**2+15*r
J = [integrate(expand(v),y) for v in (A,B,C)]
U = [factor(f.subs(y,1)) for f in J]
V = [factor(f.subs(y,r)/R) for f in J]
L = [factor(((r-y)*u+(y-1)*v)/(r-1)) for u,v in zip(U,V)]

def bracket(i,j):
    return factor(U[i]*V[j]-V[i]*U[j])

def numer(f):
    return fraction(factor(cancel(f)))[0]

W = factor(cancel(A.subs(y,s)*bracket(1,2)/bracket(1,0)-C.subs(y,s)))
g1,g2 = [numer((J[i]-W*L[i]).subs(y,s)) for i in (0,1)]
elim = Poly(gcd(resultant(P,g1,s),resultant(P,g2,s)),r).monic()
exception = [f for f,n in factor_list(elim.as_expr())[1] if Poly(f,r).degree()==11][0]
expected = r**4*(r-1)**4*(2*r-1)**2*(6*r-5)**2*exception
assert elim == Poly(expected,r).monic()
assert Poly(exception,r).is_irreducible
assert factor(P.subs(r,Rational(5,6))) == -s*(57*s-55)/18
assert g1.subs({r:Rational(5,6),s:Rational(55,57)}) != 0

# Work in the actual number field Q[r]/exception, not only modulo a prime.
def qp(f):
    a = Poly(f,r)
    return QPoly([fmpq(int(a.nth(i).p),int(a.nth(i).q)) for i in range(a.degree()+1)])

mod = qp(exception)
zero, one, kr = QPoly([0]), QPoly([1]), QPoly([0,1])
def kmul(a,b):
    return (a*b) % mod

def kinv(a):
    g,out,_ = a.xgcd(mod)
    assert g == 1
    return out % mod

lin = pdiv(g1,P,s)[1]
assert Poly(lin,s).degree() == 1
ks = -kmul(qp(lin.subs(s,0)) % mod,kinv(qp(lin.diff(s)) % mod))

def evalpoly(n):
    out = zero
    for (i,j),q in Poly(n,r,s).terms():
        out += kmul(kr**i % mod,ks**j % mod)*fmpq(int(q.p),int(q.q))
    return out % mod

def keval(f):
    n,d = fraction(cancel(f))
    return kmul(evalpoly(n),kinv(evalpoly(d)))

assert keval(P) == keval(g1) == keval(g2) == 0
Fco = [-1,20,-120,300,-330,132]
def FT(x,v):
    return [kmul(v,x**(i+1) % mod)*a for i,a in enumerate(Fco)]

def subtract(a,b,c=None):
    return [(u-v-(c[i] if c is not None else zero)) % mod for i,(u,v) in enumerate(zip(a,b))]

def polyrem(a,b):
    a = list(a)
    coeff = kinv(b[-1])
    while len(a) >= len(b):
        q = kmul(a[-1],coeff)
        j = len(a)-len(b)
        for i,d in enumerate(b):
            a[i+j] -= kmul(q,d)
        while a and a[-1] == 0:
            a.pop()
    return a

ub,vb,ww,rr = [keval(v) for v in (U[1],V[1],W,R)]
n1 = subtract(FT(one,kmul(vb,rr)),FT(kr,ub))
n2 = subtract(FT(ks,kmul(kr-1,rr)),FT(one,kmul(ww,kmul(kr-ks,rr))),FT(kr,kmul(ww,ks-1)))
assert n1[-1] != 0 and n2[-1] != 0
degrees = []
while n2:
    degrees.append(len(n2)-1)
    n1,n2 = n2,polyrem(n1,n2)
assert degrees == [5,4,3,2,1,0] and len(n1) == 1
print('The repeated-profile exception has degree eleven; its two scale quintics have gcd one over the exact number field.')

# A full specialization of the nested rational-polynomial resultant:
# both quadratic branches at each layer and all four quintic pairs.
prime,rv = 109,6
Y = nmod_poly([0,1],prime)
def inv(z):
    return pow(int(z),-1,prime)

def mFT(x,v):
    return nmod_poly([v*a*pow(x,i+1,prime) for i,a in enumerate(Fco)],prime)

mr = rv**3*(6*rv**2-15*rv+10) % prime
mp = (6*rv**2-4*rv-4)*Y**2+(-18*rv**3+29*rv**2-14*rv+5)*Y+18*rv**3-33*rv**2+15*rv
assert list(map(int,mp.coeffs())) == [65,20,79]
assert mp == int(mp[2])*(Y-64)*(Y-82)
mh = Y*(Y-1)*(Y-rv)
md = (4-2*rv)*Y**2-3*Y+rv
mm = Y**3*(6*Y**2-15*Y+10)
for sv,wantW,k1,k2,values in [(64,67,16,67,[10,97]),(82,55,11,77,[73,106])]:
    a,b,c = mh*md, mh*(Y-inv(2))*(Y-sv), -mm+30*(sv-rv)*inv(rv-1)*mh*(Y-inv(2))
    j = [v.integral() for v in (a,b,c)]
    l = [(f(1)*(rv-Y)+f(rv)*inv(mr)*(Y-1))*inv(rv-1) for f in j]
    den = (int(l[0](sv))**2+int(l[1](sv))**2) % prime
    w = sum(int(j[i](sv))*int(l[i](sv)) for i in (0,1))*inv(den) % prime
    assert w == wantW and all(f(sv) == w*e(sv) for f,e in zip(j,l))
    va,vc = a(sv),c(sv)+w
    assert va != 0
    cut = (j[2]*l[1]-j[1]*l[2])*va-(j[0]*l[1]-j[1]*l[0])*vc
    cut2,left = divmod(cut,Y**2*(Y-1)*(Y-rv)*(Y-sv))
    assert left == 0 and cut2.degree() == 2 and cut2 == int(cut2[2])*(Y-k1)*(Y-k2)
    nine = mFT(sv,(rv-1)*mr)-mFT(1,w*(rv-sv)*mr)-mFT(rv,w*(sv-1))
    for x,v in zip((k1,k2),values):
        jj,ll = int(j[1](x)),int(l[1](x))
        ten = mFT(x,ll*(rv-1)*mr)-mFT(1,jj*(rv-x)*mr)-mFT(rv,jj*(x-1))
        assert nine.degree() == ten.degree() == 5
        assert int(nine.resultant(ten)) == v
print('Full mod-109 specialization r=6: the two s branches give four quintic resultants 10, 97, 73, 106, all nonzero.')
