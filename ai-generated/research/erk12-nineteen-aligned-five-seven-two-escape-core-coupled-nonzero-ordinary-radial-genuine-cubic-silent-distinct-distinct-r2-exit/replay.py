from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from functools import reduce
from math import comb

from flint import fmpq_poly as QP, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from sympy import CRootOf, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

base = Path(__file__).resolve().parent.parent
old = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales' / 'replay.py'
assert sha256((old.parent / 'SHA256SUMS').read_bytes()).hexdigest() == '7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest() == '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
src = old.read_text().split('\nd=Fcurve.to_dict();p,t0,r0=23,22,6')
assert len(src) == 2
capture = ' assert a0(xt).n.gcd(d13).total_degree()==0'
assert src[0].count(capture) == 1
defs = src[0].replace('\nxt=-B10[0]/B10[1]', '\naffine_squares=[]\nxt=-B10[0]/B10[1]', 1)
defs = defs.replace(capture, capture + '\n affine_squares.append(a0(xt))', 1)
g = {'__file__': str(old)}
with redirect_stdout(StringIO()):
    exec(compile(defs, str(old), 'exec'), g)
assert len(g['affine_squares']) == 2

H4 = QP([1,-24,180,-528,528])
s = symbols('s')
theta = CRootOf(528*s**4-528*s**3+180*s**2-24*s+1,0)
K = QQ.algebraic_field(theta)
assert K.mod.degree() == 4
R, tau = ring('tau', K)
def anp(p):
    return K.new([QQ(int(c.numerator), int(c.denominator)) for c in reversed(p.coeffs())])

tt = QP([0,1])
d5 = lambda x: 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
A0, B0 = d5(2*tt), d5(tt)
delta0 = 16*B0-11*A0+2112*tt**5
assert A0.gcd(H4).degree() == (A0-2*B0).gcd(H4).degree() == 0
assert (16*A0-32*B0+5*delta0+19-160*tt) % H4 == QP([-70,1440,-8160,13440])
UU = 4752*tt**5-5280*tt**4+1800*tt**3-240*tt*tt+1
qr2 = 2+2*(3-40*tt)-8*UU-528*tt**5*8
assert qr2 == -80*tt*H4
ct = anp((-80*tt*H4.derivative()) % H4)
cr = anp((3-40*tt-8*UU-4224*tt**5) % H4)
assert ct != K.zero
print('quartic r=2: exact l=0 obstruction; nonharmonic late clocks avoid all old collisions')

def jet0(F):
    td, rd = F.degrees()
    co = [[0]*(td+1) for j in range(rd+1)]
    for (i,j),c in F.to_dict().items():
        co[j][i] = int(c)
    rows = [QP(row) for row in co]
    piv = []
    for k in range(td+rd+1):
        if k <= rd:
            piv.append(sum((comb(j,k)*2**(j-k)*rows[j] for j in range(k,rd+1)), QP(0)))
        parts = [piv[i] % H4 for i in range(len(piv))]
        if any(parts):
            return k, R.from_dict({(k-i,):anp(q) for i,q in enumerate(parts) if q != 0})
        piv = [u.derivative()/(k-i+1) for i,u in enumerate(piv)]
    raise AssertionError('nonzero polynomial has no first Taylor coefficient')

def lim(q):
    if q.n == 0:
        return R.zero, R.one
    w,a = jet0(q.n)
    v,b = jet0(q.d)
    assert w >= v
    if w > v:
        return R.zero, R.one
    gcd = a.gcd(b)
    return a.exquo(gcd), b.exquo(gcd)

def num(q):
    return lim(q)[0]

one = g['RF'](1)
Dg, Cp, Q, T, pi, norm = (g[k] for k in ('Dg','Cp','Q','T','pi','norm'))
assert num(Dg(one)).gcd(num(Cp(one))).degree() == 0
assert num(norm(Dg,Q)).gcd(num(norm(Cp,Q))).degree() == 0
RR,U,V = (g[k] for k in ('RR','U','V'))
det = g['guard']['silentP']
candidates = reduce(lambda a,b:a.gcd(b), map(num,
    (det, RR[0]*V[1]-RR[1]*V[0], RR[1]*U[0]-RR[0]*U[1])))
cont, factors = candidates.factor_list()
assert sorted((f.degree(),e) for f,e in factors) == [(1,2),(2,1),(2,2)]
genuine_nonzero = (num(pi), num(T(one)), num(norm(T,Q)))
for f,e in factors:
    assert any(q % f == 0 for q in genuine_nonzero)
B10 = g['B10']
lead = num(B10[2])
assert sorted((f.degree(),e) for f,e in lead.factor_list()[1]) == [(1,1),(3,1)]
assert lead.gcd(genuine_nonzero[0]).degree() == 1
drop = lead.exquo(lead.gcd(genuine_nonzero[0]))
assert drop.degree() == 3 and num(B10[1]).gcd(drop).degree() == 0
for q in g['affine_squares']:
    a,b = lim(q)
    assert a.gcd(drop).degree() == b.gcd(drop).degree() == 0
print('old 1/S/L repeats, singular silent square, and all tenth degree-drop factors excluded exactly')

# Reuse the exact degree-five projection from the published same-clock packet,
# not its later chronology assertions.
p, q0 = 157, 138
H4int = [1,-24,180,-528,528]
C = fmpz_mod_poly_ctx(p)
Q4p = C(H4int)
assert Q4p.degree() == 4 and Q4p(q0) == 0 and Q4p.derivative()(q0) != 0
F = fq_default_ctx(p,24,var='u')
Z = fq_default_poly_ctx(F)
x,t = Z.gen(),F(q0)
A,B,E = d5(2*t),d5(t),20*t-2
assert A != 0 and t != 0
b = 2*x**4-10*x**3+18*x*x
c = -x**4+6*x**3-14*x*x+8*x-4
j1 = x*x*(-3*A*x+16*B-5*A+2112*t**5*(x-1))-(E*(5*x*x-4*x)-6*x+6)
c1 = -4*x*x*(x-1)+4*x**3-2*x*x
j2 = E*b+c+5*A*x**3*(x-2)
c2 = -2*b
R5, rem = divmod(j1*c2-j2*c1,x*x)
assert R5.degree() == 5 and rem == 0
roots = R5.roots()
assert len(roots) == 5 and all(m == 1 for _,m in roots)
for y,_ in roots:
    assert y != 0 and (j1(y) != 0 or j2(y) != 0)
    j = -c1(y)/j1(y) if j1(y) != 0 else -c2(y)/j2(y)
    assert j != 0 and j*j1(y)+c1(y) == j*j2(y)+c2(y) == 0
    e,kap = j*E,(2112*t**5-4/j)/(12*A)
    gamma,xi = 20-8*e+3*j,(e-2)/j
    D = -3*x+(16*B-5*A)/A+12*kap*(x-1)
    a = -4/(A*j)
    assert 1-2*xi != 0 and a != 0
    zz = gamma/8-D(F(2))/(2*a*(1-2*xi))
    l,c0 = D[1]-a*zz,2*a*(gamma/4-2*zz)
    assert l != 0 and l*(y*y-2*y)+(1-xi*y)*c0 != 0
print('late repeats at tenth excluded at all five unit-led same-clock residues modulo 157')

jets=[]
for n in g['sqs']:
    w,a = jet0(n.n)
    v,b = jet0(n.d)
    assert w == v
    jets.append((w,a,b))
assert [(w,a.degree(),b.degree()) for w,a,b in jets] == [(35,32,35),(42,42,39)]
G = jets[0][1].gcd(jets[1][1])
assert G.degree() == 28 and all(G.gcd(b).degree() == 0 for _,a,b in jets)
assert [(f.degree(),m) for f,m in G.factor_list()[1]] == [(28,1)]
G = G.monic()

p, q0, j0 = 13, 8, 5
C = fmpz_mod_poly_ctx(p)
Q4p = C(H4int)
assert Q4p.degree() == 4 and Q4p(q0) == 0 and Q4p.derivative()(q0) != 0
def ev(c):
    z=0
    for a in c.to_list():
        z=(z*q0+int(a.numerator)*pow(int(a.denominator)%p,-1,p))%p
    return z
assert ev(ct) != 0
u0=(4*pow(j0,-1,p)-ev(cr))*pow(ev(ct),-1,p)%p
assert u0 == 7 and (ev(cr)+u0*ev(ct))*j0%p == 4
def res(poly):
    return C([ev(poly[i,]) if (i,) in poly else 0 for i in range(poly.degree()+1)])
Gm=res(G)
assert Gm.degree() == 28 and Gm(u0) == 0 and Gm.derivative()(u0) != 0
assert [int(res(b)(u0)) for _,a,b in jets] == [10,4]
print('two exact first Taylor jets (35,42) give one irreducible degree-28 field over the quartic')
out = g['test']('r2',p,q0,j0)
assert len(out[2]) == 16 and all(row[0] == '3' for row in out[2])
print('simple place (13,8,7,5): tenth residue 3; all 16 original twelfth systems have unit gcd')
print('complete distinct/distinct silent genuine-cubic r=2 exclusion; no unrestricted bound change')
