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

Q1 = 3*d*p*p-4*s*p+6*v
a,b = 3*p*p-4*p,6-4*p
Q2 = d*a*a+s*a*b+v*b*b
assert coef(Q1,0,2) == 3*d and coef(Q2,0,4) == 9*d
T = 3*S*S-15*S+20
marker = divide(16*D(S*t)-S**3*T*D(2*t),S-2)
assert marker.degrees() == (0,4,5)

# p is temporarily the normalized forward indeterminate for this gate.
driver = p*(d*p*p+6*p-2*S)*(p-2)*(p-S)
primitive = sum((coef(driver,0,i)*p**(i+1)/(i+1)
                 for i in range(driver.degrees()[0]+1)),zero)
L = 3*S**3*T*(S-p)*primitive.compose(C.constant(2),S,t)+48*(p-2)*primitive.compose(S,S,t)
assert L.compose(zero,S,t) == -fmpq(16,5)*S**4*(S-2)*(S-1)*(3*S*S-13*S+15)
assert 13**2-4*3*15 < 0
clean = divide(p*D(t*p)*L-6*S*primitive*(S*S*T*(S-p)*D(2*t)+8*(p-2)*D(S*t)),
               p*(p-2)*(p-S))
assert clean.degrees()[0] == 4
print('The first additional living origin is forbidden by the exact undivided primitive.',flush=True)

def hull_matrix(peer):
    G = [one]
    last = [zero,one] if peer else [3*v-s,s]
    for factor in ([-2*t,one],[-S*t,one],[-2*S*t*t,6*t,d],[p-1,one],last):
        new = [zero]*(len(G)+len(factor)-1)
        for i,g in enumerate(G):
            for j,a in enumerate(factor):
                new[i+j] += g*a
        G = new
    return [[sum((fmpq(42,i+j+k+1)*b-b for i,b in enumerate(G)),zero)
             for k in (0,1,2)] for j in (1,2,3)]

def determinant(M):
    return sum((M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]
                         -M[1][(i+2)%3]*M[2][(i+1)%3]) for i in range(3)),zero)

prime = 1609
assert all(prime % n != 0 for n in range(2,41))
U = fmpz_mod_poly_ctx(prime)
R = fmpz_mod_mpoly_ctx.get(('p','S','t'),modulus=prime)
def mod(f):
    return R.from_dict({a:int(b.numerator)*pow(int(b.denominator),-1,prime)%prime
                        for a,b in f.to_dict().items()})

for peer,Q,power,degree,facdegrees,label in (
    (False,Q1,63,210,[2,46,162],'singleton origin'),
    (True,Q1,45,150,[1,2,52,95],'origin peer, two nonorigin first active clocks'),
    (True,Q2,81,270,[2,2,124,142],'origin peer used among the first two active clocks'),
):
    M = hull_matrix(peer)
    E = determinant(M)
    assert E.degrees() == ((3,6,12) if peer else (3,9,18))
    norm = E.resultant(Q,'p')
    assert norm.degrees() == {(False,2):(0,21,42),(True,2):(0,15,30),
                             (True,4):(0,27,54)}[(peer,Q.degrees()[0])]
    J0 = norm.resultant(marker,'t')
    J = divide(J0,S**power)
    assert J0.degrees() == (0,degree+power,0) and J.degrees() == (0,degree,0)
    jd = mod(J).to_dict()
    Jp = U([int(jd.get((0,i,0),0)) for i in range(degree+1)])
    assert Jp.degree() == degree and Jp.gcd(Jp.derivative()).degree() == 0
    assert all(Jp(i) != 0 for i in (0,1,2,4))
    factors = Jp.factor()[1]
    assert sorted(f.degree() for f,_ in factors) == facdegrees and all(m == 1 for _,m in factors)

    exact = (norm,marker,Q,E,*[a for row in M for a in row],clean)
    tables = [mod(f).to_dict() for f in exact]
    degrees = [f.degrees() for f in exact]
    count = 0
    for f,_ in factors:
        F = fq_default_ctx(modulus=f,var='s',check_modulus=False)
        Z = fq_default_poly_ctx(F)
        z,ss = Z.gen(),F.gen()
        assert Z([F(int(a)) for a in f.coeffs()])(ss) == 0
        assert ss not in (0,1,2,4)
        ps = [ss**i for i in range(1+max(k[1] for k in degrees))]
        def poly(idx,axis,tt=None):
            values = [F(0) for _ in range(degrees[idx][axis]+1)]
            powers = None if tt is None else [tt**i for i in range(degrees[idx][2]+1)]
            for key,c in tables[idx].items():
                _,j,k = key
                values[key[axis]] += F(int(c))*ps[j]*(F(1) if powers is None else powers[k])
            return Z(values)

        nt,lt = poly(0,2),poly(1,2)
        assert nt.degree() == degrees[0][2] or lt.degree() == 5
        gt = nt.gcd(lt)
        assert gt.degree() == 1
        tt = -gt[0]/gt[1]
        assert tt != 0
        qp,ep = poly(2,0,tt),poly(3,0,tt)
        assert qp.degree() == Q.degrees()[0]
        gp = qp.gcd(ep)
        assert gp.degree() == 1
        pp = -gp[0]/gp[1]
        rows = [[poly(4+3*i+j,0,tt)(pp) for j in range(3)] for i in range(3)]
        K = None
        for i,j in combinations(range(3),2):
            kf = [rows[i][(k+1)%3]*rows[j][(k+2)%3]
                  -rows[i][(k+2)%3]*rows[j][(k+1)%3] for k in range(3)]
            if kf[2] != 0:
                K = Z([a*tt**k for k,a in enumerate(kf)])
                break
        assert K is not None and K.degree() == 2
        candidates = ((ss-4)*z*z+6*z-2*ss)*(tt*z+pp-1)*K if peer else K
        assert candidates.degree() == (5 if peer else 2)
        assert candidates.gcd(poly(13,0,tt)).degree() == 0
        count += f.degree()
    assert count == degree
    print(f'{label}: exact degree {degree}; all {count} first-living residue slots reject at 1609.',flush=True)
