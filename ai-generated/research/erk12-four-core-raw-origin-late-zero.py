"""Exact zero-dimensional obstruction to the calibrated two-interchange prefix.

This is polynomial arithmetic over Q, not a search over tableau clocks.
X-polynomials are arrays in ascending power order, over Q[r,z].
"""
from sympy import QQ, ZZ, groebner
from sympy.polys.rings import ring

R, r, z = ring('r,z', QQ)
o = R.one
Q = 6*r**2 - 15*r + 10
k = r**3*Q
T = [0, -1, 20*z, -120*z**2, 300*z**3, -330*z**4, 132*z**5]
v = sum(i*T[i]*(r**(i-1)-k) for i in range(1,7)).exquo(r-1)
L = sum(i*(i-1)*T[i]*(r**(i-1)-k) for i in range(2,7)).exquo(-40*r*(r-1)*z)
D = (Q+1)*v + Q*(r-1)**2
S = (Q+r)*v + (1+r)*Q*(r-1)**2
P = r*Q*(r-1)**2
assert k*(P-S+D) + r**2*(P-r*S+r**2*D) == 0
assert r**2*P*(r-1)*v + k*(r-1)**2*(P-S+D) == 0

def J(f):
    return [0]+[a*QQ(1,i+1) for i,a in enumerate(f)]

def X(f):
    return [0]+f

def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in rows[1:]])
               for i,x in enumerate(rows[0]) if x)

G = J([0, r*P, -(r*S+(1+r)*P), r*D+(1+r)*S+P, -((1+r)*D+S), D])
H = [0, 0, 0, 10*r, -(15*r+5), 6*r+9, -4*o]
A = det([f[2:7] for f in (G,H,X(G),X(H),X(T))])

def moments(f):
    # z^7 times the three moments with tests (1-t)t^j.
    return [sum(a*z**(7-i)*QQ(1,(j+i+1)*(j+i+2)) for i,a in enumerate(f))
            for j in range(3)]

a, b = moments(J(G)), moments(J(H))

def ell(f):
    return det([a,b,moments(f)])

B = ell(G)*ell(X(H)) - ell(H)*ell(X(G))

# Swap the order for elimination of z. The primitive normalization removes
# only nonzero rational constants, not powers of either variable.
E, zz, rr = ring('z,r', ZZ)
def integral(f):
    return f.clear_denoms()[1].set_ring(E).primitive()[1]



# Rank at most three of XG,XH,JG,JH, using all-living tail after zero.
# X^3,X^7 remove two dependence coefficients; X^4 removes beta.
# The remaining X^5 and X^6 conditions, after allowed r,D clearing:
C5=45*r*(P+(1+r)*S+r*D)-5*r*(15*r+5)*D-2*(15*r+5)*((1+r)*P+r*S)
C6=-54*r*((1+r)*D+S)+(6*r+9)*(10*r*D+(1+r)*P+r*S)
l,c5,c6,b=map(integral,(L,C5,C6,B))
a5,a6,ab=l.resultant(c5),l.resultant(c6),l.resultant(b)
assert (a5.degree(),a6.degree(),ab.degree()) == (47,47,174)
g=a5.gcd(a6).gcd(ab).primitive()[1]
rho=g.ring.gens[0]
assert g==rho**14*(rho-2)*(2*rho-1)*(3*rho**2-3*rho-1)
h=(r-2)*(2*r-1)*(3*r**2-3*r-1)
I=groebner([h.as_expr()]+[f.rem(h).as_expr() for f in (L,C5,C6,B)],
           *reversed(R.symbols),domain=QQ)
assert I.reduce(z.as_expr())[1]==0
print('PASS: the first numerical-zero living receiver cannot follow the six regular raws')
