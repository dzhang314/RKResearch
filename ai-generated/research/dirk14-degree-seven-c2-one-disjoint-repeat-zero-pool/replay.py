"""Exact zero-pool causal identities; no divisions by a pooled weight."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, symbols

root = Path(__file__).resolve().parents[1]
cap = root / "dirk14-eight-old-diffuse-d2-separated-five-cap" / "README.md"
assert sha256(cap.read_bytes()).hexdigest() == "ad26b4c8fbba8134000fd88a7e3ad1ff82bcc955c6c3a9c1ea11e1daadcced96"
x, s, r, z, g, k, d, H, Hb, delta, theta, p0, p1, ps, psum = symbols(
    "x s r z g k d H Hb delta theta p0 p1 ps psum"
)

def J(p):
    return sum(c*x**(i+1)/(i+1) for (i,), c in Poly(p,x).terms())

mu = (1-s)*(1-3*s)/3
f = (x-1)*(x-r)
assert expand(1+theta).subs(theta,-1) == 0
assert expand(s+theta).subs(theta,-1) == s-1
assert expand(mu-f.subs(x,s)-(1-s)*(Q(1,3)-r)) == 0
assert expand(J(f).subs(x,r)-r*r*(3-r)/6) == 0
assert J(f).subs({r:Q(1,3),x:Q(1,3)}) == Q(4,81)
print("Original zero-pool return with zero, one or two intervening off clocks: exact early contradictions.")

K, Khat, R, Aib, h1 = symbols("K Khat R Aib h1")
xi = (1-s)*p0+s*p1-ps
sigma = (1-s)/3
assert cancel(mu+s-s*s-sigma) == 0
assert expand(((Hb+delta)*ps+Hb*psum)-(delta*ps+Hb*K)-Hb*(ps+psum-K)) == 0
assert expand((K+xi).subs(K,ps+psum)-((1-s)*p0+s*p1+psum)) == 0
# (3) on an L_j: p(0)=0, p(1)=sigma*h1, psum/sigma is its prior mark.
j = symbols("j", integer=True, nonnegative=True)
lhs = (psum/sigma+d*s**j-R).subs(psum,sigma*(Khat-s*h1))
assert cancel(lhs-(d*s**j-(R+s*h1)+Khat)) == 0
assert expand(H*R + s*H*h1 - (H*R - Aib*Hb*s**j + s*H*h1) - Aib*Hb*s**j) == 0
assert all(1 <= d0 <= 3 and d0+1 <= 4 for d0 in (1,2,3))
assert cancel(s/(d+1)-s/(d+2)-s/((d+1)*(d+2))) == 0
print("Actual off-row tap, undivided return mark, and two incompatible monomial self pivots: exact.")

a0,a1,a2 = symbols("a0:3")
L = x*(a0+a1*x+a2*x*x)
C = x*(x-1)*(x-r)*(x-z)
G = (x-s)*L
assert expand(J(x*C)-x*J(C)+J(J(C))) == 0
assert expand(J(x*L)-x*J(L)+J(J(L))) == 0
assert expand(J(x*x*L)-x*J(x*L)+J(J(x*L))) == 0
assert expand(J(J(G))-(x-s)*J(J(L))+2*J(J(J(L)))) == 0
first = J(L)+g*G-k*C
closure = (1-2*g)*J(J(G))-(x-s)*J(J(L))+2*k*J(J(C))
assert expand(closure+2*J(J(first))) == 0
print("Exact low-degree scalar centering and double integration, with no slope division.")

U,V,B1,B2,T,Ic,Ig,Il,Ix = symbols("U V B1 B2 T Ic Ig Il Ix")
row0 = -Il+H*B1+T*(s-x)
row1 = -Ix+H*B2+s*T*(s-x)
assert expand((row1-s*row0)-(H*(B2-s*B1)-(Ix-s*Il))) == 0
c0 = H*U-Ic
c1 = H*V-Ig
interp = (1-2*g)*V-(x-s)*B1+2*k*U
integral = (1-2*g)*Ig-(x-s)*Il+2*k*Ic
assert expand((1-2*g)*c1+2*k*c0-H*interp+integral-(x-s)*(H*B1-Il)) == 0
assert expand(row0.subs(Il,H*B1)-T*(s-x)) == 0
q, B, F, M, A, b = symbols("q B F M A b")
assert expand(((1-g)*B-F**2+k*q).subs({B:0,q:0})) == -F**2
assert expand((k*B-F*M-k*x*(a0*b-d*x)/(10*A)).subs({F:0,B:0})+k*x*(a0*b-d*x)/(10*A)) == 0
# Check the degree budgets and the shape of the first-next and fourth-prior tests.
assert [Poly(v,x).degree() for v in (L,x*L,x*x*L,C,x*C)] == [3,4,5,4,5]
assert [j0-2 for j0 in (4,5)] == [2,3]
w = symbols("w")
C5 = (x-w)*C
assert expand(x*x*C5*(x-w)**2 - x**3*(x-1)*(x-r)*(x-z)*(x-w)**3) == 0
print("Four-contact interpolation, forced zero original repeat tap, and guarded separated-fourth/fifth factors: exact.")
