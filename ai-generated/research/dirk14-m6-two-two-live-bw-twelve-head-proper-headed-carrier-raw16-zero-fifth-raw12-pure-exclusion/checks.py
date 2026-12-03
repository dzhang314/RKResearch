"""Symbolic verification of the original two-row functional, mismatch and shift."""
import sys
import sympy as s
direct=sys.argv[1:] == ['direct']
assert direct or sys.argv[1:]==['fast']
F,G,Hp,Hr,beta,lam,g,q,nu,z,v,t,P,sig,a,b,k=s.symbols(
    "F G Hp Hr beta lambda g q nu z v t P sigma a b k")
Up,Ur=F*beta+G*Hp, G*Hr
def eq(lhs,rhs=0): assert s.cancel(lhs-rhs)==0
if direct:
    # Independently construct the functional in the U-perpendicular line.
    vec=s.Matrix([-Ur,Up]); normalization=(s.Matrix([Hp,Hr]).T*vec)[0]
    ep,er=(lam*vec/normalization).applyfunc(s.cancel)
else:
    ep,er=(s.Matrix([[Hp,Hr],[Up,Ur]]).inv()*s.Matrix([lam,0])).applyfunc(s.cancel)
eq(ep*Hp+er*Hr,lam)
eq(ep*Up+er*Ur)
Bx=-F/G
eq(ep*beta,lam/Bx)
kap=(beta*g-Hp*q)/Up
eq(beta*g-Hp*q-kap*Up)
eq(er*(-Hr*q-kap*Ur),lam*(g/Bx-q))
print("Two genuine carrier rows: exact dual normalization, scalar coefficient and unmatched diagonal identity.")

# Fifth hull: only the fifth exterior has a nonzero literal scalar input;
# take an arbitrary lower prefix but no fifth diagonal, beta_pure=0.
if direct:
    Z=s.diag(s.symbols("prior_clock"),v,z)
    T=s.Matrix([[s.symbols("j"),0,0],[s.symbols("l"),0,0],[s.symbols("m"),t,nu]])
    E=s.Matrix([0,P,0])
    eq(((Z*T-T*Z-T*T)*E)[2],(z-v-nu)*t*P)
else:
    x_t=z*t*P
    t_x=t*v*P
    t_t=t*0+nu*t*P
    eq(x_t-t_x-t_t,(z-v-nu)*t*P)
print("The true fifth commutator gives (x-v-nu) times the actual strict tap and nonzero fifth input.")

# Check the moment differencing algebra by polynomial identities; neither
# adjacent recurrence factor is ever inverted in the proof.
m0,m1,m2=s.symbols("m0 m1 m2")
rec1=(1/k-b)*m1-a*m0
rec2=(1/(k+1)-b)*m2-a*m1
d1=m2-z*m1;d0=m1-z*m0
lhs=(z/k-(a+b*z))*(1/(k+1)-b)*d1-a*(z/(k+1)-(a+b*z))*d0
eq(lhs,(z/k-(a+b*z))*rec2-z*(z/(k+1)-(a+b*z))*rec1)
xi=nu/z
L=(1-xi*k)*(1-b*(k+1)); R=a*(1-xi*(k+1))
eq((lhs.subs(a,nu-b*z))*k*(k+1)/z, (L*d1-k*R*d0).subs(a,nu-b*z))
eq(L.subs(k,1/xi-1),xi-b)
print("Undivided moment differencing and the shifted root: L(1/xi-1)=xi-b.")

# Square Vandermonde underlying the zero-diagonal exit. The alternating
# polynomial identity is exact in five independent indeterminates.
ss=s.symbols("s0:5")
if direct:
    from itertools import permutations
    # Compare sparse coefficient dictionaries. The ordinary determinant
    # has exponent vectors all permutations of 0..4.
    alt=0
    for p in permutations(range(5)):
        sign=(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))
        alt+=sign*s.prod(ss[j]**p[j] for j in range(5))
    assert s.Poly(alt,*ss)==s.Poly(s.prod(ss[j]-ss[i] for j in range(5) for i in range(j)),*ss)
else:
    M=s.Matrix([[ss[j]**i for j in range(5)] for i in range(5)])
    assert s.Poly(M.det(method="domain-ge"),*ss)==s.Poly(s.prod(ss[j]-ss[i] for j in range(5) for i in range(j)),*ss)
print("Five nonzero distinct clock weights cannot have all the moments of degrees two through six zero.")
