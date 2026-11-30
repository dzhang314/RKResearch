"""Exact low-row and causal-restoration identities for one shared old copy."""
from sympy import Matrix, Rational, factor, simplify, symbols

r, u, y, v = symbols("r u y v")
C = Matrix([[1, 1, 1], [0, r, u], [0, r*r, u*u]])
taps = C.inv()*Matrix([u,u**2/2,u**3/3])
G = factor(taps[1])
assert simplify(G - u**3/(6*r*(u-r))) == 0
d3 = factor((Matrix([[0,r**3,u**3]])*taps)[0]-u**4/4)
assert simplify(d3 - u**3*(u-2*r)/12) == 0
t3 = factor(d3/G)
assert simplify(t3-r*(u-r)*(u-2*r)/2) == 0
# J terms are those at the retained labels, not recomputed from a scalar rule.
T = [0, 0, 0, t3]
L = [1]+[r*u**(j-1) for j in range(1,4)]
after = [factor((t-r**j+l)/(r*(u-r))) for j,(t,l) in enumerate(zip(T,L))]
assert after == [0, 0, 1, 3*u/2]
assert G.subs(u,2*r) == Rational(4,3)*r
assert t3.subs(u,2*r) == 0
# Verify the only possibly future evaluation position is at a zero G row.
e0 = Matrix([[1-r/u,r/u]+[0]*2])
col = Matrix([0]+list(symbols("G1:4")))
outside_lower = [(i,j) for i in range(4) for j in range(i+1,4)]
assert all((col*e0)[i,j] == 0 for i,j in outside_lower)
print("true shared tap and cubic, u=2r, causal transfer, four literal primitive comparisons")

# Useful second-contact exact identity for a possible multi-copy repair.
# Both actual unpadded strict rows already determine this nonzero slope.
h_u = u**3/6
h_v = v**3*(v-2*u)/(6*(u-2*v))
taps_v = Matrix([[1,1,1],[0,u,v],[0,u*u,v*v]]).inv()*Matrix([v,v*v/2,v**3/3+h_v])
d4_u = (u**5/2-u**5/5)/h_u
d4_v = ((Matrix([[0,u**4,v**4]])*taps_v)[0]-v**5/5)/h_v
assert simplify((d4_v-d4_u)/(v-u)-3*(u-v)**2/(5*(2*u-v))) == 0
print("restored fourth scalar ratio has nonzero second-contact slope")
