from hashlib import sha256
from pathlib import Path
from flint import fmpz_mod_poly_ctx
import sympy as s

base = Path(__file__).resolve().parent.parent
pins = [["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"]]
for packet, digest in pins:
    assert sha256((base / packet / 'SHA256SUMS').read_bytes()).hexdigest() == digest
sym = base / pins[-1][0] / 'replay.py'
assert sha256(sym.read_bytes()).hexdigest() == '6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
arith = {}
exec(compile(sym.read_text().split('\nclass Chart:')[0], str(sym), 'exec'), arith)

# The two top coefficients of the genuine LB division determine its exact
# linear quotient. Work before any specialization or inversion of epsilon.
X, e, j, z, r, ep, a = s.symbols('X e j z r ep a')
Q = X**2-e*X+j
Q2 = Q.subs(X, 2)
xi = (e-2)/j
ga = 20-8*e+3*j
beta = ga/4-2*z
chi = 1-3*j*ep/2
E = 2*z-2*chi/3-3*e+3*j/2+s.Rational(14, 3)
ell = Q2/E
D2 = -r*(1-2*xi)*z-ga*(xi*r-1)/4
D = a*((z+r*beta*ep)*(X-2)+D2)
KV = (14-3*X**2-3*X)/12+s.cancel((X-1)*((3*X-7)*Q2+Q)/(X-2))/(3*Q2)
NB = s.Poly(s.cancel((4*ell*X**2*D/Q2-(2*X*(X-2)+12*ell*KV)*a*(X-r))*E/a), X)
assert NB.degree() == 3
assert s.cancel(NB.nth(3)-ep*(4*r*beta-2*j)) == 0
# T is monic of degree two with linear coefficient -(2+xi/ep).
LB_num = NB.nth(3)*X+NB.nth(2)+(2+xi/ep)*NB.nth(3)
assert s.cancel(LB_num-ep*((4*r*beta-2*j)*X+2*j*r)) == 0
Lc = (4*z*(X-2)+ga+2-e-4*chi*(X-1))/5
Mp = 4*(X-1)/5-ell*(X-2)
Ep = 4*ell*X**2/Q2+a*(X-r)*Mp
B10E = s.Poly(s.cancel(3*j*Ep*E+a*Lc*((4*r*beta-2*j)*X+2*j*r)), X)
assert B10E.degree() == 2
print('exact LB quotient: (a*epsilon/E)*((4*r*beta-2*j)*X+2*j*r); B10*E is integral')

K = arith['GF'](47)
R, x = arith['ring']('x', K)
t, rho = K(32), K(17)
D5 = lambda y: 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
A, B = D5(2*t), D5(t)
def quo(f, g):
    h, rest = divmod(f, g)
    assert rest == R.zero
    return h

def H0(x):
    return 2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3

f = x*x*(2-x)
assert 3*A*f(rho) != K.zero
kap = H0(rho)/(3*A*f(rho))
Fh = H0(x)-3*A*kap*f
aa = 4*Fh[3,]/A
q = quo(Fh, x-rho)/Fh[3,]
ee, jj = -q[1,], q[0,]
q2 = q(K(2))
assert (A, B, kap, aa, ee, jj, q2) == tuple(map(K, (17,32,26,39,29,27,20)))
xibar, gabar = (ee-2)/jj, 20-8*ee+3*jj
Dpoly = -3*x+(16*B-5*A)/A+12*kap*(x-1)
assert aa*rho*(1-2*xibar) != K.zero and xibar == K.one
zz = -(Dpoly(K(2))+aa*gabar*(xibar*rho-1)/4)/(aa*rho*(1-2*xibar))
bbeta = gabar/4-2*zz
den = 2*zz-K(2)/3-3*ee+3*jj/2+K(14)/3
assert zz == K(26) and bbeta == K(21) and den == K(33)
assert Dpoly[1,]-aa*zz == K.zero and aa*rho*bbeta == K(11)
lplus = q2/den
assert lplus == K(12)
print('epsilon reduces to zero with unit pre-division pi numerator 11; reciprocal roots 0 and 1')

vals = {e:int(ee),j:int(jj),z:int(zz),r:int(rho),a:int(aa),ep:0}
def red(c):
    h = s.cancel(c.subs(vals))
    return int(s.numer(h))*pow(int(s.denom(h)),-1,47)%47

b10 = [red(B10E.nth(i)) for i in range(3)]
assert b10 == [42,28,38]
mod = fmpz_mod_poly_ctx(47)
B10 = mod(b10).monic()
assert B10.degree() == 2 and all(B10(y) != 0 for y in range(47))
assert B10 == mod([11,23,1])
print('B10*E residues 42,28,38; monic irreducible quadratic Y^2+23Y+11')

P = -4*D5(t*x)/(3*A)
m = R(K(1)/3)+(A+4*B)*(x-2)/(3*A)+kap*(x-1)*(x-2)
J = (x-1)*q*aa*(x-rho)
assert quo(12*P+x**3*(3*x*x-15*x+20),x-2)-Dpoly*f == J
Lcv = R(K(31))+20*x
assert all(Lcv.get((i,),K.zero)==K(red(s.Poly(Lc,X).nth(i)))     for i in range(2))
Id = 3*jj*(1-x)+Dpoly*Lcv
Hd = f*Id+Lcv*J

U = s.Poly.from_dict({(i,):int(v) for i,v in enumerate(B10.coeffs())}, s.symbols('Y'), domain=K)
L = arith['Ext'](U)
Y = L.generator
ev = lambda h: sum(L(v)*Y**i for (i,),v in h.items())
assert ev(Id) == 16*Y-22 and ev(Id) != L.zero
V = ev(Hd)/ev(Id)
W = ev(P)-ev(m)*V
assert V == 16*Y+3 and W == 3*Y-3
print('actual tenth: scaled head denominator 16Y-22, V=16Y+3, W=3Y-3')

R0 = f-4*(x-1)*q/q2
R1 = quo((x-1)*(-3*x*(3*x-7)/2+q*(-3/q2+(K(15)/2+3*(4-ee)/q2)*(x-2)/q2)),3*(x-2))
R2 = (x-1)*(3*x-7+q/q2)/3
vp = K.one/zz-1
wp = P.get((5,),K.zero)-m.get((2,),K.zero)*vp
lead_row = (vp*R1.get((3,),K.zero)-3*wp/2, vp*R2.get((3,),K.zero)+wp)
lead_rhs = vp*vp-vp*R0.get((3,),K.zero)
assert (vp,wp,*lead_row,lead_rhs) == tuple(map(K,(37,14,43,6,41)))
print('scaled pole donor: V/X^3=37, W/X^5=14; square row (43,6) with RHS 41')
M = [list(map(L, lead_row)),[V*ev(R1)-3*Y*W/2,V*ev(R2)+(Y-2)*W]]
rhs = [L(lead_rhs),V*V-V*ev(R0)]
det = arith['det'](M,L.one)
assert det == L(-22) and det != L.zero
k,u = arith['solve'](M,rhs,L.one)
assert (k,u) == (22*Y+11,22-Y)
assert [arith['dot'](w,(k,u)) for w in M] == rhs
print('actual pole+tenth square determinant -22; k=22Y+11, u=22-Y')

a1 = -3*k/2-u
at_one = lambda g: L(g(K.one))
b1 = -(at_one(R0)+k*at_one(R1)+u*at_one(R2))+a1*at_one(m)
b0 = -a1*at_one(P)
w = 10*Y-10
assert b1 == -1-w and b0 == w and w != L.one
print('finite old clock reduces to 1; its integral head reduces to 1 or 10Y-10')
print('necessary conditions only; physical eleventh and whole disc remain unresolved')
