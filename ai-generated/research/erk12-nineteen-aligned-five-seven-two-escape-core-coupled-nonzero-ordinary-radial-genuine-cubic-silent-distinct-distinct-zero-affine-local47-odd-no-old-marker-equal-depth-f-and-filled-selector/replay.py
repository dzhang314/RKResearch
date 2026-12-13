from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
from flint import nmod_poly

base = Path(__file__).resolve().parent.parent
model = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'
direct = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-direct-equal-depth-guarded-projection'

def verifies(path, expected):
    assert sha256(path.read_bytes()).hexdigest() == expected, path

verifies(direct / 'SHA256SUMS', 'f4baef44964da9648c4e48996c42afe284612c4a95fc566d6ce8d1dd52512c42')
verifies(model / 'SHA256SUMS', '7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verifies(model / 'replay.py', '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')

p = 47
def poly(cs):
    return nmod_poly(cs, p)

t = poly([0, 1])
q_t = 528*t**4 - 528*t**3 + 180*t**2 - 24*t + 1
L_full = -40*t*q_t
V0_full = 20*t**2*q_t.derivative()
W_full = V0_full - L_full
E_full = -3*t**4 + 2*t**3 + 15*t**2 - 5*t - 3
N_full, D_full = 2*E_full, 3*L_full + E_full
C_full = 5*t**5 + 8*t**4 + 11*t**3 + 36*t**2 + t + 7
i2, i3 = pow(2, -1, p), pow(3, -1, p)
VF_full = (7*i3*E_full + C_full)*E_full**2 + 81*W_full**2 + 3*i2*(15*t-7)*W_full*E_full
assert N_full.degree() == 4 and D_full.degree() <= 5 and VF_full.degree() <= 13

def d5(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1

A_full = d5(2*t)
B_full = d5(t)

src = (model / 'replay.py').read_text()
fence = '\nfac=G.factor()'
assert src.count(fence) == 1
head = src.split(fence, 1)[0]
assert head.rstrip().endswith('G=sqs[0].n.gcd(sqs[1].n)')
values = {'__file__': str(model / 'replay.py')}
exec(compile(head, str(model / 'replay.py'), 'exec'), values)
G, x = values['G'], values['t0']
assert tuple(G.degrees()) == (127, 36)
F = G // x
assert x*F == G and tuple(F.degrees()) == (126, 36)
raw = F.to_dict()
content = reduce(gcd, (int(v) for v in raw.values()), 0)
assert content > 0 and len(raw) <= 127*37
print('canonical primitive F bidegree', tuple(F.degrees()), 'terms', len(raw), flush=True)

Nps = [N_full**j for j in range(37)]
Dps = [D_full**j for j in range(37)]
weights = [Nps[j]*Dps[36-j] for j in range(37)]
rows = [poly([]) for _ in range(127)]
for (i, j), value in raw.items():
    i, j, value = int(i), int(j), int(value)//content % p
    assert 0 <= i <= 126 and 0 <= j <= 36
    if value != 0:
        rows[i] += value*weights[j]
Fe = poly([])
for row in reversed(rows):
    Fe = t*Fe + row
assert Fe.degree() <= 306
if Fe.degree() < 0:
    print('F_e is identically zero; no finite F support established')
    raise SystemExit(0)

guard = t*A_full*L_full*E_full*D_full*VF_full
support = Fe
excluded = []
while support.degree() > 0:
    h = support.gcd(guard)
    if h.degree() == 0:
        break
    assert (support % h).degree() == -1
    excluded.append(h.degree())
    support = support // h
print('F_e degree', Fe.degree(), 'paid guard removal degrees', tuple(excluded),
      'paid support degree', support.degree(), flush=True)
if support.degree() == 0:
    print('no paid equal-depth residue support after exact guard saturation')
    raise SystemExit(0)
assert support.gcd(guard).degree() == 0

def R(x):
    return poly([x % p]) % support if isinstance(x, int) else x % support

def inv(x):
    r, s = support, R(x)
    a, b = R(0), R(1)
    while s.degree() >= 0:
        q, z = divmod(r, s)
        r, s, a, b = s, z, b, R(a-q*b)
    assert r.degree() == 0
    vi = R(a*pow(int(r[0]), -1, p))
    assert R(vi*R(x)) == R(1)
    return vi

class XP:
    # Small normalized-X polynomials over the guarded univariate quotient.
    def __init__(self, value=0):
        if isinstance(value, XP):
            self.a = value.a
            return
        self.a = [R(v) for v in (value if isinstance(value, (list, tuple)) else [value])]
        while self.a and self.a[-1].degree() < 0:
            self.a.pop()

    def degree(self):
        return len(self.a)-1

    def __getitem__(self, j):
        return self.a[j] if 0 <= j < len(self.a) else R(0)

    def __eq__(self, y):
        return self.a == XP(y).a

    def __add__(self, y):
        y = XP(y)
        return XP([self[j]+y[j] for j in range(max(len(self.a),len(y.a)))])
    __radd__ = __add__

    def __neg__(self):
        return XP([-e for e in self.a])

    def __sub__(self, y):
        return self + (-XP(y))

    def __rsub__(self, y):
        return XP(y) + (-self)

    def __mul__(self, y):
        y = XP(y)
        if not self.a or not y.a:
            return XP()
        out = [R(0) for _ in range(len(self.a)+len(y.a)-1)]
        for i, a in enumerate(self.a):
            for j, b in enumerate(y.a):
                out[i+j] = R(out[i+j]+a*b)
        return XP(out)
    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        u = XP(1)
        for _ in range(n):
            u = u*self
        return u

    def eval(self, y):
        result = R(0)
        y = R(y)
        for e in self.a[::-1]:
            result = R(result*y+e)
        return result

    def qr(self, y):
        y = XP(y)
        assert y.a
        if self.degree() < y.degree():
            return XP(), self
        r = self.a.copy()
        q = [R(0) for _ in range(self.degree()-y.degree()+1)]
        b = inv(y.a[-1])
        for j in reversed(range(len(q))):
            q[j] = R(r[j+y.degree()]*b)
            for i, v in enumerate(y.a):
                r[j+i] = R(r[j+i]-q[j]*v)
        return XP(q), XP(r)

    def exact(self, y):
        q, r = self.qr(y)
        assert r.degree() == -1 and XP(y)*q == self
        return q

T = R(t)
A, B, L, V0, Wt = map(R, (A_full, B_full, L_full, V0_full, W_full))
E, De, Ne, Ct, Vf = map(R, (E_full, D_full, N_full, C_full, VF_full))
r = R(Ne*inv(De))
v = R(r*inv(2-r))
s = R(3*i2*Wt*inv(E))
assert R(3*L*v-E) == R(0)
assert R(De*(2-r)-6*L) == R(0)
assert R(s*L*v-i2*Wt) == R(0)

h0, h3, Ch = R(3-40*T), R(-528*T**5), R(20*T-2-20*T*R(q_t))
assert R(1+h0+2*Ch-L) == R(0)
K = R((2+h0*r+Ch*r*r)*inv(r*r*(2-r)))
e = R((2+h0*r)*inv(r*r))
j = R(-2*inv(r))
U0 = R((L-V0)*i2)
bc = R(-(U0*r+V0)*inv(r*r*L))
zc = R((20*K-8*e+3*j)*pow(8,-1,p)-bc*i2)
kap = R((K-h3)*inv(3*A))

X = XP([0,1])
XX = X*T
DP = XX**5*132 - XX**4*330 + XX**3*300 - XX**2*120 + XX*20 - 1
GZ = XX**4-2*XX**3-3*XX**2+4*XX+5
gx = GZ*inv(T**4)
Phash = GZ*pow(5,-1,p)
P = DP*R(-4*inv(3*A))
p1 = (XX-i2)*R(-176*T**4*inv(A))
assert gx*p1 == P
f = X**2*(2-X)
Q = XP([j,-e,K])
Sc = (X-1)*Q
Zc = XP([bc,zc])
Jc = (X-r)*R(4*inv(A))
Dold = -3*X + R((16*B-5*A)*inv(A)) + (X-1)*R(12*kap)
Mold = XP(i3)+(X-2)*R((A+4*B)*inv(3*A))+(X-1)*(X-2)*kap
Gc = f*Zc + X*Sc
Nold = f*Dold + Sc*Jc
assert (X-2)*Nold == 12*P+X**3*(3*X**2-15*X+20)
Ap = (X-2)*(Sc-X*(X-2)*Zc)
J = X**2-5*X-9
Bp = X**2*(3*X**2-15*X+20)
assert Bp == 3*X**2*J

An = Ap*inv(j)
a0 = R(9+15*T+36*s+7*L*v)
a1 = R(-10-14*T+4*s+37*L*v)
assert An.qr(J)[1] == XP([a0,a1])
F0 = R(7*L*v+36*s*s+(15*T-7)*s+Ct)
assert R(E*E*F0 - Vf) == R(0) and F0.gcd(support).degree() == 0
assert ((1+X*s)*An+2*DP).qr(J)[1] == XP([F0,12*F0])
qc = (An-2*Phash).qr(J)[1]
assert R(qc[0]-9*qc[1]) == R(0)

alpha, beta = R(-9*qc[1]), F0
LD = (1+X*s)*alpha+X*beta
LZ = (Ap*LD+DP*R(2*j*alpha)-X*Phash*R(2*j*beta)).exact(Bp)
assert LZ.degree() <= 1
H = Gc*LD-Nold*LZ
I = Zc*LD-Dold*LZ
h = H.exact(gx)
assert h.degree() <= 1 and I.degree() <= 2
mu = inv(2*T)
assert H.eval(mu).gcd(support).degree() == 0
assert H.eval(1) == I.eval(1) and Mold.eval(1) == P.eval(1)
assert Mold.eval(2) == R(i3) and P.eval(2) == R(-4*i3)
B2 = (Mold*h-p1*I).exact(X-1)
assert B2.degree() <= 2
at2 = B2.eval(2)
assert R(3*gx.eval(2)*at2-H.eval(2)-4*I.eval(2)) == R(0)
ha, hb = h[1], h[0]
at_h = R(B2[0]*ha*ha-B2[1]*ha*hb+B2[2]*hb*hb)
factors = support.gcd(R(at2*at_h))
print('original divided profile and filled gcd degree', factors.degree(), flush=True)

def factor_tuple(f):
    return tuple(int(f[i]) for i in range(f.degree()+1))

parts = [] if factors.degree() == 0 else factors.factor()[1]
odd = [(f,e) for f,e in parts if f.degree()>1 and f.degree()%2==1]
print('filled gcd factor degree and multiplicity', tuple(sorted((f.degree(),e) for f,e in parts)))
print('necessary odd nonrational support', tuple(sorted((f.degree(),e,factor_tuple(f)) for f,e in odd)),
      flush=True)
