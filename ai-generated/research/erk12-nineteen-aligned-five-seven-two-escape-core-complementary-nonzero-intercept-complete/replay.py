from itertools import combinations
from flint import (fmpq, fmpq_mpoly_ctx, fmpz_mod_mpoly_ctx,
                   fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx)

C = fmpq_mpoly_ctx.get(('p', 'S', 't'))
p, S, t = C.gens()
axes = (p, S, t)
zero, one = C.constant(0), C.constant(1)
d5 = [-1, 20, -120, 300, -330, 132]

def coef(f, axis, k):
    return C.from_dict({tuple(0 if i == axis else j for i, j in enumerate(a)): b
                        for a, b in f.to_dict().items() if a[axis] == k})

def divide(f, g):
    q, r = divmod(f, g)
    assert r == 0, (f.degrees(), g)
    return q

def prem(f, g, axis):
    x = axes[axis]
    m = g.degrees()[axis]
    lead = coef(g, axis, m)
    while f != 0 and f.degrees()[axis] >= m:
        n = f.degrees()[axis]
        f = lead*f-coef(f, axis, n)*x**(n-m)*g
        assert f == 0 or f.degrees()[axis] < n
    return f

def D(x, denominator=one):
    return sum((a*x**j*denominator**(5-j) for j, a in enumerate(d5)), zero)

d = S-4
s = 2*d+6*t
v = d+6*t-2*S*t*t
alpha = s-3*v
Q = 3*d*p*p-4*s*p+6*v
discriminant = 18*(S-2)**2*t*t-d*d-6*d*t
assert 8*discriminant == 16*s*s-72*d*v

# Scaled known living hull. List indices are powers of the physical clock.
G = [one]
for factor in ([-2*t,one],[-S*t,one],[-2*S*t*t,6*t,d],[3*v-s,s],[p-1,one]):
    new = [zero]*(len(G)+len(factor)-1)
    for i, g in enumerate(G):
        for j, a in enumerate(factor):
            new[i+j] += g*a
    G = new
M = [[sum((fmpq(42,i+j+k+1)*b-b for i, b in enumerate(G)),zero)
      for k in (0,1,2)] for j in (1,2,3)]
E = sum((M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]
                  - M[1][(i+2)%3]*M[2][(i+1)%3]) for i in range(3)),zero)

# The undivided quiet-pair driver equation; N is a fixed multiple of
# the actual scaled marker, in physical clock units.
T = 3*S*S-15*S+20
def N(x, denominator=one):
    return S*S*T*(S*t*denominator-x)*D(2*t)+8*(x-2*t*denominator)*D(S*t)

W = (p**5*alpha*D(alpha,s)*N(1-p)
     - 27*v**3*(54*v*v-45*p*v*s+10*p*p*s*s)*(1-p)*D(1-p)*N(alpha,s))
Er, Wr = (prem(a,Q,0) for a in (E,W))
assert Er.degrees() == (1,11,21) and Wr.degrees() == (1,18,23)
EN = divide(Er.resultant(Q,'p'),d**2)
WN = divide(Wr.resultant(Q,'p'),d**7*(S-2)**2*v**5*discriminant)
assert EN.degrees() == (0,21,42) and WN.degrees() == (0,21,33)

# Here p is a polynomial indeterminate for the normalized *forward* clock.
driver = p*(d*p*p+6*p-2*S)*(p-2)*(p-S)
primitive = sum((coef(driver,0,j)*p**(j+1)/(j+1)
                 for j in range(driver.degrees()[0]+1)),zero)
assert C.from_dict({(i-1,j,k): b*i for (i,j,k),b in primitive.to_dict().items()}) == driver
L = 3*S**3*T*(S-p)*primitive.compose(C.constant(2),S,t)+48*(p-2)*primitive.compose(S,S,t)
clean_num = p*D(t*p)*L-6*S*primitive*(S*S*T*(S-p)*D(2*t)+8*(p-2)*D(S*t))
clean = divide(clean_num,p*(p-2)*(p-S))
assert clean.degrees()[0] == 4

def assignment_bound(weights):
    # Every allowed row i / column j entry has weight <= U_i+V_j.
    # The returned dual sum therefore bounds every determinant term.
    n = len(weights)
    u = [0]*(n+1)
    v = [0]*(n+1)
    matching = [0]*(n+1)
    way = [0]*(n+1)
    for i in range(1,n+1):
        matching[0] = i
        j0 = 0
        dist = [10**9]*(n+1)
        used = [False]*(n+1)
        while True:
            used[j0] = True
            i0 = matching[j0]
            delta,j1 = 10**9,-1
            for j in range(1,n+1):
                if not used[j]:
                    c = -weights[i0-1][j-1]-u[i0]-v[j]
                    if c < dist[j]:
                        dist[j],way[j] = c,j0
                    if dist[j] < delta:
                        delta,j1 = dist[j],j
            for j in range(n+1):
                if used[j]:
                    u[matching[j]] += delta
                    v[j] -= delta
                else:
                    dist[j] -= delta
            j0 = j1
            if not matching[j0]:
                break
        while j0:
            j1 = way[j0]
            matching[j0] = matching[j1]
            j0 = j1
    U,V = ([-k for k in x[1:]] for x in (u,v))
    assert all(weights[i][j] <= U[i]+V[j] for i in range(n) for j in range(n))
    return sum(U)+sum(V)

def syl_bound(A, B, f):
    a = [f(coef(A,2,k)) for k in range(A.degrees()[2]+1)]
    b = [f(coef(B,2,k)) for k in range(B.degrees()[2]+1)]
    m,n = len(a)-1,len(b)-1
    w = [[a[j-i] if 0 <= j-i <= m else -10**6 for j in range(m+n)] for i in range(n)]
    w += [[b[j-i] if 0 <= j-i <= n else -10**6 for j in range(m+n)] for i in range(m)]
    return assignment_bound(w)

def negative_valuation(f, divisor):
    if f == 0:
        return -10**6
    n = 0
    while True:
        q, r = divmod(f,divisor)
        if r != 0:
            return -n
        n += 1
        f = q

def valuation_bound(A,B,f):
    return -syl_bound(A,B,lambda g: negative_valuation(g,f))

q0 = 2*S*S-8*S+9
assert syl_bound(EN,WN,lambda g: g.degrees()[1] if g != 0 else -10**6) == 1563
assert valuation_bound(EN,WN,S) == 294
assert valuation_bound(EN,WN,d) == 195
# The affine scale change alters the resultant only by a rational unit.
E_shift,W_shift = (a.compose(p,S,(t-S+4)/3) for a in (EN,WN))
assert valuation_bound(E_shift,W_shift,q0) == 36
print('Exact Sylvester bounds: degree <=1563, S^294, (S-4)^195 and (2S^2-8S+9)^36 divisibility.',flush=True)

prime = 1697
assert all(prime % n != 0 for n in range(2,42))
R = fmpz_mod_mpoly_ctx.get(('p','S','t'),modulus=prime)
P = fmpz_mod_poly_ctx(prime)
def mod(f):
    return R.from_dict({a: int(b.numerator)*pow(int(b.denominator),-1,prime)%prime
                        for a,b in f.to_dict().items()})

J = mod(EN).resultant(mod(WN),'t')
assert J.degrees() == (0,1563,0)
jd = J.to_dict()
J = P([int(jd.get((0,i,0),0)) for i in range(1564)])
Y = P.gen()
J,r = divmod(J,Y**294*(Y-4)**195*(2*Y*Y-8*Y+9)**36)
assert r == 0 and J.degree() == 1002 and J.gcd(J.derivative()).degree() == 0
assert J.gcd(Y*(Y-1)*(Y-2)*(Y-4)*(2*Y*Y-8*Y+9)).degree() == 0
factors = J.factor()[1]
assert len(factors) == 16 and all(m == 1 for _,m in factors)
print('Full-degree deflated projection at 1697: degree 1002, squarefree, 16 residue fields; no bad clock scale.',flush=True)

exact = (EN,WN,Er,Wr,*[a for row in M for a in row],clean)
tables = [mod(a).to_dict() for a in exact]
degrees = [a.degrees() for a in exact]
no_p,no_clean = [],[]
for f,_ in factors:
    F = fq_default_ctx(modulus=f,var='s',check_modulus=False)
    Z = fq_default_poly_ctx(F)
    z,ss = Z.gen(),F.gen()
    assert Z([F(int(a)) for a in f.coeffs()])(ss) == 0
    ps = [ss**i for i in range(1+max(x[1] for x in degrees))]
    assert ss not in (0,1,2,4) and 2*ss*ss-8*ss+9 != 0
    def poly(idx,axis,tt=None):
        values = [F(0) for _ in range(degrees[idx][axis]+1)]
        powers = None if tt is None else [tt**i for i in range(degrees[idx][2]+1)]
        for key,c in tables[idx].items():
            _,j,k = key
            values[key[axis]] += F(int(c))*ps[j]*(F(1) if powers is None else powers[k])
        return Z(values)

    e,w = poly(0,2),poly(1,2)
    assert e.degree() == 42 or w.degree() == 33
    gt = e.gcd(w)
    assert gt.degree() == 1
    tt = -gt[0]/gt[1]
    assert tt != 0
    s0,v0 = 2*(ss-4)+6*tt,ss-4+6*tt-2*ss*tt*tt
    gp = (3*(ss-4)*z*z-4*s0*z+6*v0).gcd(poly(2,0,tt)).gcd(poly(3,0,tt))
    if gp.degree() == 0:
        no_p.append(f.degree())
        continue
    assert gp.degree() == 1 and s0 != 0 and v0 != 0
    pp = -gp[0]/gp[1]
    assert pp != 0 and pp*s0 != 3*v0

    rows = [[poly(4+3*i+j,0,tt)(pp) for j in range(3)] for i in range(3)]
    K = None
    for i,j in combinations(range(3),2):
        kf = [rows[i][(k+1)%3]*rows[j][(k+2)%3]
              - rows[i][(k+2)%3]*rows[j][(k+1)%3] for k in range(3)]
        if kf[2] != 0:
            K = Z([a*tt**k for k,a in enumerate(kf)])
            break
    assert K is not None and K.degree() == 2
    quartic = poly(13,0,tt)
    assert K.gcd(quartic).degree() == 0
    no_clean.append(f.degree())

assert sorted(no_p) == [2,5,6,16,21,56,114,290] and sum(no_p) == 510
assert sorted(no_clean) == [1,2,2,67,70,75,112,163] and sum(no_clean) == 492
print('510 scale residues reject the same-pair root; all 492 others reject the first extra living clock.',flush=True)
