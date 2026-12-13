from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import comb, gcd, lcm
from collections import Counter
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales",
    "7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection",
    "119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-simple-factor-coverage",
    "e681950b93426e004749ec505fb9fa7c644f3c4e3d9cc6dc3d7ac439c1075160"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets",
    "a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate",
    "9bb3282a91cce44ff5a69479af052c772b569193e3b6e645a111c335886f73e5"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-late-singleton-projective-chart",
    "d36c18fb6662ba90f6c027569258b11b6b75c0bc190188a0d1188ae3c83704f2"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-late-singleton-reverse-pair-condition",
    "736713dd2dfa10d577fc4cd368a4dac7fb2f43965c2cb6d4e864eeff7f40d687"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-double-square-ratio-gate",
    "0d667ab2e53e6a31d42944288656fe5f407b4ed77350a93b4ebb089357b7967d"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-six-singleton-quartic-recovery",
    "a619c2437069d1019d5f00ca0aaf1aed8bc49f73011f5841accc105ce8d3d19c"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-zero-square-criterion",
    "d63fd6af374cb14987cc664f42a8fd5f7ef43c20c460977dc92186ba1f13b50e"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
EXACT_REPLAY = '8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
p, t0 = 47, 37

def deadline(sig, frame):
    print('OPEN resource cap; no complete fibre result', flush=True)
    raise SystemExit(2)

signal.signal(signal.SIGALRM, deadline)
signal.setitimer(signal.ITIMER_REAL, 145)
assert len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
for name, expected in PINS:
    path = base / name
    mf = (path / 'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest() == expected, name
    for line in mf.decode().splitlines():
        hx, rel = line.split('  ', 1)
        assert sha256((path / rel).read_bytes()).hexdigest() == hx, (name, rel)

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
src = base / EXACT / 'replay.py'
raw = src.read_bytes()
assert sha256(raw).hexdigest() == EXACT_REPLAY
prefix, marker, _ = raw.decode().partition('\nns=[]\nfor ii in combinations(range(4),3):')
assert marker and 'assert all(z.degrees()==(131,33)' in prefix
env = {'__file__': str(src)}
with redirect_stdout(StringIO()):
    exec(compile(prefix, str(src), 'exec'), env)
assert 'ns' not in env
F0 = env['rd'](env['g']['Fcurve']).n
M0 = env['M']
assert F0.degrees() == (126,36)
assert len(M0) == 4 and all(len(row) == 3 for row in M0)
assert all(e.degrees() == (131,33) for row in M0 for e in row)
g = env['g']
signal.setitimer(signal.ITIMER_REAL, 25)

def primitive(polys):
    ds = [v.to_dict() for v in polys]
    den = lcm(*(int(c.denominator) for d in ds for c in d.values()))
    ints = [{ij: int(c.numerator)*(den//int(c.denominator)) for ij,c in d.items()} for d in ds]
    co = gcd(*(c for d in ints for c in d.values()))
    assert co > 0
    return [{ij: c//co for ij,c in d.items()} for d in ints]

ground = fmpz_mod_poly_ctx(p)
def fibre(data):
    deg = max((int(j) for i,j in data), default=-1)
    out = [0 for _ in range(deg+1)]
    for (i,j), c in data.items():
        j = int(j)
        out[j] = (out[j] + (int(c)%p)*pow(t0,int(i),p)) % p
    return ground(out)

[f0] = primitive([F0])
m0 = primitive([e for row in M0 for e in row])
F = fibre(f0)
m = [fibre(u) for u in m0]
M = [m[i:i+3] for i in range(0,12,3)]
print('target fixed affine t=37 mod47; archived rank-zero metadata only: 12 geometric roots', flush=True)
if F == ground(0):
    print('OPEN specialized canonical F identically zero', flush=True)
    raise SystemExit(0)

def det3(rows):
    a,b,c = rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

support = F
for js in combinations(range(4),3):
    support = support.gcd(det3([M[j] for j in js]))
assert 0 <= support.degree() <= F.degree() <= 36
if support.degree() > 0:
    support = support.monic()
    _, factors = support.factor()
else:
    support, factors = ground(1), []
def key(f):
    return tuple(int(a) for a in f.coeffs())
factors = sorted(factors, key=lambda q: (q[0].degree(),key(q[0])))
check = ground(1)
s = ground.gen()
for f, ex in factors:
    assert ex > 0 and f.is_monic() and f.degree() > 0
    rr = s % f
    for k in range(1,f.degree()+1):
        rr = rr.pow_mod(p,f)
        if k < f.degree() and f.degree() % k == 0:
            assert (rr-s).gcd(f).degree() == 0
    assert rr == s % f
    check *= f**ex
assert check == support
print('joint fibre degrees',F.degree(),support.degree(),'factors',
      [(key(f),e) for f,e in factors], flush=True)

class Open(Exception):
    pass
class Out(Exception):
    pass
class Reject(Exception):
    pass

def inspect(factor):
    if factor.degree() == 1:
        K = fq_default_ctx(p,1,var='a')
        r = K(-int(factor[0]))
    else:
        K = fq_default_ctx(modulus=factor,var='a',fq_type='FQ_NMOD')
        r = K.gen()
    R = fq_default_poly_ctx(K)
    t, zero, one = K(t0), K(0), K(1)
    x, Z0 = R.gen(), R(0)
    def c(a):
        return R([a])
    def pc(poly,i):
        return poly[i] if i <= poly.degree() else zero
    def evaluate(poly,u):
        v = zero
        for a in reversed(poly.coeffs()):
            v = v*u+a
        return v
    def raw_ground_at(poly):
        v = zero
        for a in reversed(poly.coeffs()):
            v = v*r+K(int(a))
        return v
    def ground_at(poly):
        return raw_ground_at(poly%factor)
    assert K.degree() == factor.degree() and raw_ground_at(factor) == zero

    def echelon(A,width):
        work = [list(row) for row in A]
        rank = 0
        for j in range(width):
            if rank == len(work):
                break
            h = next((i for i in range(rank,len(work)) if work[i][j] != zero),None)
            if h is None:
                continue
            work[rank],work[h] = work[h],work[rank]
            iv = one/work[rank][j]
            work[rank] = [a*iv for a in work[rank]]
            for i in range(len(work)):
                if i != rank and work[i][j] != zero:
                    w = work[i][j]
                    work[i] = [a-w*b for a,b in zip(work[i],work[rank])]
            rank += 1
        return rank,work
    rows = [[ground_at(e) for e in row] for row in M]
    rank,_ = echelon(rows,3)
    assert rank <= 2
    if rank != 2:
        raise Out('common M rank '+str(rank))

    def d5(X):
        return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    def iv(a,b,label):
        if a.gcd(b).degree() != 0:
            raise Open(label)
        v = a.inverse_mod(b)
        assert (a*v)%b == R(1)
        return v
    D = d5(x).monic()
    T0 = (x-1)*(132*x**7*c(one/K(7))-55*x**6+60*x**5-30*x**4
                  +20*x**3*c(one/K(3))-x**2*c(one/K(2)))
    L = R([rows[0][1]+D[1]*rows[3][0]]+[row[0] for row in rows])
    cols = [L,(x*L)%D,(x*x*L)%D]
    assert [[pc(col,j) for col in cols] for j in range(1,5)] == rows
    A = d5(2*t)
    if A == zero:
        raise Out('filled fixed-marker collision')
    Rstar = (L*T0*iv(x-c(2*t),D,'filled linear inverse'))%D
    if Rstar.gcd(D).degree() != 0:
        raise Out('singular primitive marker remainder')
    U = (-T0*c(one/t)*iv(Rstar,D,'inverse primitive marker remainder'))%D
    if U.degree() > 3:
        raise Reject('true inverse cubic has degree at most three')
    Qz,rest = divmod(U,x-c(2*t))
    if rest != Z0:
        raise Reject('true filled factor does not divide inverse cubic')
    if U.degree() != 3:
        raise Out('double leader drop: not finite both')
    assert Qz.degree() == 2
    Qy = Qz.compose(1-x).monic()
    S0 = -Qy[1]
    if S0**2-4*Qy[0] == zero:
        raise Out('coincident double residues')
    if Qy[0] == zero:
        raise Reject('distinct off-marker doubles cannot have a reflected zero')
    assert Qy.gcd(d5(x)).degree() == 0
    oth = c(S0)-x
    E = (d5(x)*oth**3*(6*oth**2-15*x*oth+10*x*x)-x**5*d5(oth))%Qy
    if E.degree() != 1:
        raise Reject('distinct finite reverse orientation has no affine selector')
    rho = -E[0]/E[1]
    y = S0-rho
    if evaluate(Qy,rho) != zero:
        raise Reject('reverse orientation selector is not a double root')
    assert rho != zero and y != zero and rho != y and evaluate(Qy,y) == zero

    def rf(v,name):
        den = ground_at(fibre(v.d.to_dict()))
        if den == zero:
            raise Open('nonunit original coefficient '+name)
        return ground_at(fibre(v.n.to_dict()))/den
    def xp(poly,name):
        return R([rf(a,name+'['+str(i)+']') for i,a in enumerate(poly.a)])
    Q,T = xp(g['Q'],'Q'),xp(g['T'],'T')
    assert Q.degree() == T.degree() == 2 and Q[2] == T[2] == one
    zs = (x-2)*c(rf(g['zeta'],'safe zeta'))+c(rf(g['gamma'],'safe gamma')/K(4))
    harmonic = x*x*(2-x)
    VT = (harmonic+x*(x-1)*Q*iv(zs,T,'old safe secant quotient norm'))%T
    j0,j1 = (rf(g['sqrs'][0][i],'true tenth j'+str(i)) for i in (0,1))
    if j1 == zero:
        raise Open('nonunit original tenth j1')
    x10 = -j0/j1
    dg = evaluate(xp(g['Dg'],'Dg'),x10)
    if dg == zero:
        raise Open('nonunit original Dg(X10)')
    v10 = evaluate(xp(g['Hg'],'Hg'),x10)/dg

    dt = D.compose(x*c(t))
    rr = Rstar.compose(x*c(t))
    def extended(head):
        return [dt,-head,-x*head,-x*x*head,-rr]
    augmented = [[evaluate(e,one) for e in extended(R(1))]]
    for mod,head in ((Q,harmonic),(T,VT)):
        rv = [e%mod for e in extended(head)]
        augmented.extend([[pc(e,i) for e in rv] for i in (0,1)])
    augmented.append([evaluate(e,x10) for e in extended(c(v10))])
    hrank, solved = echelon(augmented,4)
    if hrank != 4:
        raise Open('no unit four-row minor in actual six-singleton system')
    params = [row[-1] for row in solved[:4]]
    if any(sum((v*w for v,w in zip(row[:4],params)),zero) != row[4] for row in augmented):
        raise Reject('unit six-row recovery contradicts an actual remaining row')
    H,I = rr+dt*c(params[0]),R(params[1:])
    assert H.gcd(dt).degree() == 0

    q = xp(g['qq'],'ordinary q')
    m1 = xp(g['m'],'ordinary m')
    S = xp(g['rr'],'ordinary R')-q*m1
    P = d5(x*c(t))*c(-K(4)/(K(3)*A))
    assert q.degree() <= 1 and S.degree() <= 3 and P.degree() == 5
    N = H*H-S*H*I-q*P*I*I
    O = (x-1)*Q*T*(x-c(x10))
    assert N.degree() <= 10 and O.degree() == 6 and O[6] == one
    U4,rest = divmod(N,O)
    if rest != Z0:
        raise Reject('nonzero exact old-factor remainder after paid square reduction')
    if N == Z0:
        assert q == Z0 and H == S*I
        raise Open('zero reduced square; primitive singleton scale unpaid')
    assert 0 <= U4.degree() <= 4
    if q == Z0:
        raise Open('zero reduced q; compensated late ratio input unpaid')

    lam = next((i for i in range(5) if evaluate(U4,(one-K(i))/t) != zero),None)
    assert lam is not None
    shift = K(lam)
    d = evaluate(U4,(one-shift)/t)
    Xhom = (x*c(one-shift)-1)*c(one/t)
    Qw = sum((c(pc(U4,i))*Xhom**i*x**(4-i) for i in range(5)),Z0)*c(one/d)
    assert Qw.degree() == 4 and Qw[4] == one

    def square(z):
        xz = (one-z)/t
        pv = evaluate(P,xz)
        assert pv != zero
        return z*evaluate(S,xz)/pv,-z*z*evaluate(q,xz)/pv
    ar,cr = square(rho)
    ay,cy = square(y)
    assert cr != zero or cy != zero

    class B:
        def __init__(self,d0=0):
            if isinstance(d0,B):
                self.d = d0.d
            elif isinstance(d0,dict):
                self.d = {k:v for k,v in d0.items() if v != zero}
            else:
                v = K(d0) if isinstance(d0,int) else d0
                self.d = {} if v == zero else {(0,0):v}
        def __add__(self,other):
            out = dict(self.d)
            for key,v in B(other).d.items():
                out[key] = out.get(key,zero)+v
            return B(out)
        __radd__ = __add__
        def __neg__(self):
            return B({k:-v for k,v in self.d.items()})
        def __sub__(self,other):
            return self+(-B(other))
        def __rsub__(self,other):
            return B(other)+(-self)
        def __mul__(self,other):
            out = {}
            for (i,j),v in self.d.items():
                for (k,l),w in B(other).d.items():
                    key = (i+k,j+l)
                    out[key] = out.get(key,zero)+v*w
            return B(out)
        __rmul__ = __mul__
        def project(self,A,B0):
            out = {}
            for (i,j),v in self.d.items():
                assert i <= A and j <= B0
                for u in range(i+1):
                    for z in range(j+1):
                        key = (A-i+u,B0-j+z)
                        out[key] = out.get(key,zero)+v*K(comb(i,u)*comb(j,z))*shift**(u+z)
            return B(out)

    xi,zi = B({(1,0):one}),B({(0,1):one})
    def Bfn(a,b,c0):
        a,b,c0 = B(a),B(b),B(c0)
        return a*b*rho+((a-rho)*(B(rho)-2*b)-b*rho)*c0
    def Mr(a,b):
        return (B(3*rho*rho)-4*(B(a)+b)*rho+6*B(a)*b)*(one/rho)
    def square_norm(l,m):
        e0,e1 = m*m*cy-l*l*cr,l*m*ay-l*l*ar
        return e0*e0-e0*e1*ar+e1*e1*cr
    Astar = square_norm(2*xi-rho,Mr(xi,y)).project(4,0)
    A14 = square_norm(-Bfn(xi,zi,y)*(one/(y*(y-rho))),Mr(xi,zi)).project(4,4)
    assert Astar.d and A14.d
    sgcd = Qw.gcd(R([Astar.d.get((i,0),zero) for i in range(5)])).degree()

    def reflected(poly,v):
        out = B()
        for a in reversed(poly.coeffs()):
            out = out*((1-v)*(one/t))+a
        return out
    hx,hz = reflected(H,xi),reflected(H,zi)
    ix,iz = reflected(I,xi),reflected(I,zi)
    qx,qz = reflected(q,xi),reflected(q,zi)
    K14 = xi*(2*xi-rho)*qx*hz*ix+zi*(B(rho)-2*zi)*qz*hx*iz
    K17 = xi*qx*Bfn(xi,y,zi)*hz*ix-zi*zi*(zi-rho)*(rho-2*y)*qz*hx*iz
    K18 = zi*zi*(zi-rho)*(2*y-rho)*qz*hx*iz+xi*qx*Bfn(y,xi,zi)*hz*ix

    coeff = [Qw[i] for i in range(4)]
    b0,b1,b2 = (x**3+x*x*c(coeff[3])+x*c(coeff[2])+c(coeff[1]),
                x*x+x*c(coeff[3])+c(coeff[2]),x+c(coeff[3]))
    delay = (b0,b1,b2)
    def mul(a,b):
        cc = [R(0) for _ in range(5)]
        for i in range(3):
            for j in range(3):
                cc[i+j] = (cc[i+j]+a[i]*b[j])%Qw
        for i in (4,3):
            for j in range(3):
                cc[i-3+j] = (cc[i-3+j]-cc[i]*delay[j])%Qw
        return tuple(cc[:3])
    pair_one = (R(1),Z0,Z0)
    wgen,vgen = (x,Z0,Z0),(Z0,R(1),Z0)
    wp,vp = [pair_one],[pair_one]
    for _ in range(6):
        wp.append(mul(wp[-1],wgen))
        vp.append(mul(vp[-1],vgen))
    basis = [mul(wp[i],vp[j]) for j in range(3) for i in range(4)]
    def from_pair(z):
        return [pc(e,i) for e in z for i in range(4)]
    def pair(b):
        v = [R(0) for _ in range(3)]
        for (i,j),a in b.d.items():
            u = mul(wp[i],vp[j])
            v = [(r+w*c(a))%Qw for r,w in zip(v,u)]
        return tuple(v)
    def joint(A,B0):
        u,v = pair(A),pair(B0)
        cols = [from_pair(mul(a,b)) for a in (u,v) for b in basis]
        return echelon(list(zip(*cols)),24)[0]

    ranks = [joint(A14,K14.project(5,5))]
    for g0 in (K17,K18):
        ranks.append(12 if sgcd == 0 else joint(Astar,g0.project(5,6)))
    msg = 'projective shift='+str(lam)+' common quadratic-square gcd degree='+str(sgcd)+' joint ranks='+str(ranks)
    if all(rk == 12 for rk in ranks):
        raise Reject(msg)
    raise Open(msg+'; required rank loss remains for at least one mate')

counts = Counter()
for f,ex in factors:
    try:
        inspect(f)
    except Open as e:
        state,why = 'OPEN',str(e)
    except Out as e:
        state,why = 'OUT',str(e)
    except Reject as e:
        state,why = 'REJECT target',str(e)
    else:
        raise AssertionError('missing explicit result')
    counts[state] += f.degree()
    print('factor',key(f),'degree',f.degree(),state,why,flush=True)
print('scoped geometric residue counts, not lifts',sorted(counts.items()),flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
