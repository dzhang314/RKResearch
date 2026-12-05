from itertools import combinations, permutations
from math import comb, lcm
from flint import fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

prime = 4001
R = fmpz_mod_poly_ctx(prime)
q = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435]) / 6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]) / 24310,
}
assert fmpz(prime).is_prime()
inv = {i: pow(i, -1, prime) for i in range(1, 24)}
for j, P in q.items():
    assert P.degree() == j and P[j] == 1
    for k in range(j):
        assert sum(v/((i+k+1)*(i+k+2)) for i, v in enumerate(P.coeffs())) == 0
assert q[7].gcd(q[8]) == 1

Kc = {j: [int(i.p)*pow(int(i.q), -1, prime) % prime for i in P.coeffs()]
      for j, P in q.items()}
K = {j: R(c) for j, c in Kc.items()}
contexts = {}
def roots(P):
    fac = P.factor()[1]
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, _ in fac))
    if deg not in contexts:
        F = fq_default_ctx(prime, deg)
        contexts[deg] = (F, fq_default_poly_ctx(F))
    F, FP = contexts[deg]
    rr = FP([int(v) for v in P.coeffs()]).roots()
    assert len(rr) == P.degree() and all(m == 1 for _, m in rr)
    return F, FP, [r for r, _ in rr]

def right(F, FP, J, b):
    Q = J(FP([b, F.one()-b]))
    return sum((v*inv[i+1]*inv[i+2] for i, v in enumerate(Q.coeffs())), F.zero())

def right_norm(G):
    ans = roots(G)
    if ans is None:
        return None
    F, FP, rr = ans
    X = FP.gen()
    out = F.one()
    for S in combinations(range(8), 5):
        J = FP.one()
        for k in S:
            J *= X-rr[k]
        for j, b in enumerate(rr):
            if j not in S:
                out *= right(F,FP,J,b)
    vv = [int(w) for w in out.to_list()]
    assert all(a == 0 for a in vv[1:])
    return vv[0] if vv else 0

def interpolate(xs, ys):
    out, basis = R.zero(), R.one()
    X = R.gen()
    for x, y in zip(xs, ys):
        u = (y-int(out(x))) * pow(int(basis(x)), -1, prime) % prime
        out += u*basis
        basis *= X-x
    return out

def integ(F, FP, J, mark):
    return FP([F.zero()]*(mark+1) +
              [v*inv[i+mark+1] for i, v in enumerate(J.coeffs())])

degree = 5*comb(7, 5) + 7*comb(6, 4)
xs, values = [], []
for eta in range(prime):
    zz = right_norm(K[8]+eta*K[7])
    if zz is not None:
        xs.append(eta)
        values.append(zz)
    if len(xs) == degree+1:
        break
assert len(xs) == degree+1
T = interpolate(xs, values)
assert T.degree() == degree == 210 and int(T.leading_coefficient()) == 1491
print("Moving right degree and leading residue:", T.degree(), int(T.leading_coefficient()))
fac = T.factor()[1]
assert all(e == 1 for _, e in fac)
assert sorted(g.degree() for g, _ in fac)==[1,1,1,5,5,197]
assert K[7].gcd(K[8]) == 1
records = []
for g,e in fac:
    F=fq_default_ctx(modulus=g)
    FP=fq_default_poly_ctx(F)
    Y=FP.gen()
    eta=F.gen()
    assert FP([int(v) for v in g.coeffs()])(eta).is_zero()
    K7=FP(Kc[7])
    G=FP(Kc[8])+eta*K7
    fs=G.factor()[1]
    assert all(e==1 for _,e in fs) and not G(0).is_zero() and not G(1).is_zero()
    solve=[]
    ls=[f for f,_ in fs if f.degree()==1]
    qs=[f for f,_ in fs if f.degree()==2]
    for B in ls:
        b=-B[0]/B[1]
        for U in qs+[F1*F2 for F1,F2 in combinations([f for f in ls if f!=B],2)]:
            J,r=divmod(G,B*U)
            assert not r and J.degree()==5
            if right(F,FP,J,b).is_zero():
                solve.append((b,U,J))
    assert len(solve)==1
    b,U,J=solve[0]
    x,a=Y,-U[1]-Y
    Ka=K7(a)%U
    assert U.gcd(Ka).degree()==0
    I1,I2=integ(F,FP,J,1),integ(F,FP,J,2)
    k=K7%J
    r0=I1%J
    xr0=(Y*r0)%J
    v2=I2%J
    Pa=(I2(a)-x*I1(a))%U
    col=[(Ka*(v2[j]-x*r0[j])-Pa*k[j])%U for j in range(5)]
    xcol=[((col[j-1] if j else FP.zero())-J[j]*col[4])%U for j in range(5)]
    x2r0=Y*xr0%J
    cc=[col,xcol,[-r0[j] for j in range(5)],[-xr0[j] for j in range(5)],[-x2r0[j] for j in range(5)]]
    det=FP.zero()
    for perm in permutations(range(5)):
        v=cc[0][perm[0]]*cc[1][perm[1]]*cc[2][perm[2]]*cc[3][perm[3]]*cc[4][perm[4]]
        n=sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
        det+=(-v if n%2 else v)
    common=U.gcd(det)
    assert common.degree() == 0
    records.append((g.degree(), tuple(sorted(f.degree() for f,_ in fs)), len(U.factor()[1]), common.degree()))
assert sorted(records) == [
    (1, (1, 1, 1, 5), 2, 0),
    (1, (1, 2, 2, 3), 1, 0),
    (1, (1, 2, 5), 1, 0),
    (5, (1, 1, 1, 1, 4), 2, 0),
    (5, (1, 2, 2, 3), 1, 0),
    (197, (1, 1, 1, 1, 1, 1, 2), 2, 0),
]
print("Moving unique right-stop fields, unit denominators, both orientations, 5-by-5 gcd degree:")
for row in sorted(records):
    print(*row)
from fractions import Fraction
from flint import nmod_mat

Bq = [(-1)**(8-j)*comb(8,j)*comb(8+j,j) for j in range(9)]
r7 = [-1,63,-945,5775,-17325,27027,-21021,6435]
assert Bq[0] == 1
assert all(sum(Fraction(v,j+k+1) for j,v in enumerate(Bq)) == 0 for k in range(8))
assert all(sum(Fraction(v,(j+k+1)*(j+k+2)) for j,v in enumerate(r7)) == 0 for k in range(7))

def check_fixed(p, radau):
    assert fmpz(p).is_prime()
    ring = fmpz_mod_poly_ctx(p)
    X = ring.gen()
    B = ring(Bq)
    G = ring(r7) if radau else B.derivative()
    assert G.degree() == 7 and int(G(0)) and int(G(1))
    roots = G.roots()
    assert len(roots) == 7 and all(m == 1 for _,m in roots)
    rr = sorted(int(x) for x,_ in roots)
    assert G.gcd(B) == 1
    gr = rr if radau else [0]+rr
    d = 4 if radau else 5
    assert all(int(B(x)) for x in gr)
    counts, products = [0,0], [1,1]
    for ids in combinations(gr,d):
        J = ring.one()
        for j in ids:
            J *= X-j
        I1, I2 = (X*J).integral(), (X**2*J).integral()
        r0 = I1 % J
        rx = X*r0 % J
        rxx = X*rx % J
        def det(cols, rows):
            return int(nmod_mat([[int(c[j]) for c in cols] for j in rows],p).det())
        if not radau:
            # Eight late: the four-column hull-only dependence is impossible.
            cols = [r0,rx,I2%J,B%J]
            delta = next((v for rows in combinations(range(d),4)
                          if (v:=det(cols,rows))),0)
            assert delta
            counts[0] += 1
            products[0] = products[0]*delta % p
        for a,x in permutations([k for k in gr if k not in ids and k != 0],2):
            P = I2-x*I1
            r1 = (P-(P(a)/B(a))*B)%J
            cols = [r0,rx,rxx,r1] if radau else [r1,X*r1%J,-r0,-rx,-rxx]
            delta = det(cols,range(d))
            assert delta
            counts[1] += 1
            products[1] = products[1]*delta % p
    if radau:
        assert counts == [0,210] and products == [1,47185]
        label = 'Fixed right-Radau'
    else:
        assert counts == [56,252] and products == [84077,98438]
        label = 'Fixed Lobatto'
    print(label,'prime',p,'eight/nine counts:',counts,'products:',products)

check_fixed(100483,False)
check_fixed(77569,True)
