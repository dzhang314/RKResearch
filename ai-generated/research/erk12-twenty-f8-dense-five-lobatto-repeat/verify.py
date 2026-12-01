"""Exact symbolic and split-place scalar gates for the repeated Lobatto width-20 splice."""
import sympy as S
from itertools import permutations
Y,l,t=S.symbols("Y l t")
q=S.Rational
G=Y**5-q(5,2)*Y**4+q(25,11)*Y**3-q(10,11)*Y**2+q(5,33)*Y-q(1,132)
U=Y**4-2*Y**3+q(4,3)*Y**2-Y/3+q(1,42)
P=Y*(Y-1)
I=lambda f,x:S.integrate(f,(Y,0,x))
for pol,deg in ((G,5),(U,4)):
    assert S.Poly(pol,Y).degree()==deg and S.Poly(pol,Y).LC()==1
    assert all(I(P*pol*Y**k,1)==0 for k in range(deg))
assert G.subs(Y,1)==q(1,132)
assert I(Y*G,1)/G.subs(Y,1)==q(1,42)
assert I(Y*U,1)-U.subs(Y,1)/42==q(1,4410)
assert S.expand(G.subs(Y,(Y+1)/2)-Y*(33*Y**4-30*Y*Y+5)/1056)==0

# Guard and node test for the purely old non-square case on this fixed grid.
znum=-2*l*(l+1)
zden=(l-3)*(3*l-1)
old=S.Poly(G.subs(Y,l),l,domain=S.QQ)
assert all(old.eval(a)!=0 for a in (0,1,-1,q(1,3),q(3,5),3))
assert S.expand(znum-zden+(l-1)*(5*l-3))==0
Gz=S.Poly(sum(S.Poly(G,Y).nth(i)*znum**i*zden**(5-i)for i in range(6)),l,domain=S.QQ)
assert old.gcd(Gz).degree()==0
print("Exact old last active clock cannot be an endpoint or any interior Lobatto label")

# The true early functional coefficients, from the original integrals on B4.
basis=[P*Y**k for k in range(3)]
mr=lambda fs:S.Matrix([[f(u) for f in fs]for u in basis])
row0=lambda f:I(f,1)
rowl=lambda f:I(f,l)
eval_l=lambda f:f.subs(Y,l)
M=mr((row0,rowl,eval_l))
assert S.factor(M.det())==-l**4*(l-1)**4/120
T=mr((lambda f:I(f,t),))
a=-t**2*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
b=-t**2*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
g=S.cancel((T[0]-a*M[0,0]-b*M[0,1])/M[0,2])
assert all(S.cancel(x)==0 for x in M*S.Matrix([a,b,g])-T)
Sp=P**2
U2=P*(Y-q(1,2))*(Y-l)
nu=l**3*(6*l*l-15*l+10)
assert S.expand(30*I(Sp,l)-nu)==0
assert 30*I(Sp,1)==1 and I(U2,1)==-q(1,120)
assert S.cancel(I(U2,l)-nu*I(U2,1))==0 and U2.subs(Y,l)==0

# Split prime transfer: there are exactly five possible reductions, all distinct.
# Integer polynomial is 132 G; 132 and all displayed denominators are units.
prime=239
residues=(61,99,120,141,179)
assert S.isprime(prime)
mod=S.Poly(132*G,Y,modulus=prime).monic()
assert mod==S.Poly(S.prod(Y-r for r in residues),Y,modulus=prime)
assert mod.gcd(mod.diff()).degree()==0 and not ({0,1}&set(residues))
def gate(r,s):
    nu=r**3*(6*r*r-15*r+10)
    al= -s*s*(s-r)**2*(2*r*s-3*r-4*s+5)*pow((r-1)**3%prime,-1,prime)
    be= -s*s*(s-1)**2*(-5*r*r+4*r*s+3*r-2*s)*pow((r*(r-1))**3%prime,-1,prime)
    return (al+nu*be)%prime
checks=tuple(gate(r,s)for r,s in permutations(residues,2))
assert len(checks)==20 and all(checks)
assert checks==(54,99,83,98,57,230,23,228,154,225,15,86,12,217,10,183,142,157,141,186)
print("Split prime",prime,"nodes",residues,"all ordered alpha+nu beta units",checks)
