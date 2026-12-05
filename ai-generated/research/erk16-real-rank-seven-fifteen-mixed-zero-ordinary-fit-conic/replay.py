from itertools import combinations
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

def norms(G):
    ans = roots(G)
    if ans is None:
        return None
    F, FP, rr = ans
    X = FP.gen()
    L, R0 = F.one(), F.one()
    for S in combinations(range(8), 5):
        J = FP.one()
        for j in S:
            J *= X-rr[j]
        for j, b in enumerate(rr):
            if j not in S:
                L *= sum((v*b**i*inv[i+2] for i, v in enumerate(J.coeffs())), F.zero())
                R0 *= right(F, FP, J, b)
    def scalar(z):
        v = [int(w) for w in z.to_list()]
        assert all(i == 0 for i in v[1:])
        return v[0] if v else 0
    return scalar(L), scalar(R0)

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

def conic_norm(G):
    ans=roots(G)
    if ans is None: return None
    F,FP,rr=ans
    yy=[F.one()-x for x in rr]
    out=F.one()
    for i,u in enumerate(yy):
        for a,b in combinations([x for j,x in enumerate(yy) if i!=j],2):
            out*=3*u*u-4*u*(a+b)+6*a*b
    v=[int(w) for w in out.to_list()]
    assert not any(v[1:])
    return v[0] if v else 0
xs, left, right_values, conic = [], [], [], []
for eta in range(prime):
    vals = norms(K[8]+eta*K[7])
    if vals is None:
        continue
    xs.append(eta)
    left.append(vals[0])
    right_values.append(vals[1])
    cc = conic_norm(K[8]+eta*K[7])
    assert cc is not None
    conic.append(cc)
    if len(xs)==211:
        break
assert len(xs)==211
L, T, M = [interpolate(xs, v) for v in [left,right_values,conic]]
assert [v.degree() for v in [L,T,M]] == [210,210,84]
assert [int(v.leading_coefficient()) for v in [L,T,M]] == [1237,1491,3335]
assert L.gcd(M)==1 and T.gcd(M)==1
cf=M.factor()[1]
assert all(e==1 for _,e in cf)
assert sorted(v.degree() for v,_ in cf)==[1,1,2,4,4,5,5,6,27,29]
print("Left, right and conic norm degrees:", L.degree(),T.degree(),M.degree())
print("Leading residues at 4001:", [int(v.leading_coefficient()) for v in [L,T,M]])
print("Both primitive/conic gcds are one; conic residue factor degrees:", sorted(v.degree() for v,_ in cf))

# Fixed simple Lobatto nine-node test (all nonunit numerical root triples).
legendre = [(-1)**(8-j)*comb(8,j)*comb(8+j,j) for j in range(9)]
for p,expected in ((1033,189),(100483,55982)):
    assert fmpz(p).is_prime()
    R0=fmpz_mod_poly_ctx(p)
    G=R0(legendre).derivative()
    rr=G.roots()
    assert G.degree()==7 and len(rr)==7 and all(m==1 and z!=0 and z!=1 for z,m in rr)
    y=[1]+[1-int(z) for z,m in rr]  # include numerical forward zero; no unit
    product,count=1,0
    for u in y:
        for a,r in combinations([q for q in y if q!=u],2):
            value=(3*u*u-4*u*(a+r)+6*a*r)%p
            assert value
            product=product*value%p
            count+=1
    assert count==168 and product==expected
    print("Fixed Lobatto prime",p,"nonzero conics:",count,"product",product)

records=[]
for g,e in sorted(cf,key=lambda d:d[0].degree()):
    d=g.degree()
    F=fq_default_ctx(modulus=g)
    FP=fq_default_poly_ctx(F)
    X=FP.gen(); eta=F.gen()
    Gy=(FP(Kc[8])+eta*FP(Kc[7]))(1-X)
    fs=Gy.factor()[1]
    assert all(m==1 for _,m in fs) and not Gy(0).is_zero() and not Gy(1).is_zero()
    ext=lcm(*(f.degree() for f,_ in fs))
    if ext>1:
        F=fq_default_ctx(prime,d*ext)
        FP=fq_default_poly_ctx(F)
        X=FP.gen()
        ee=FP([int(v) for v in g.coeffs()]).roots()
        assert len(ee)==d and all(m==1 for _,m in ee)
        eta=ee[0][0]
        Gy=(FP(Kc[8])+eta*FP(Kc[7]))(1-X)
    raw=Gy.roots(); rr=[r for r,m in raw]
    assert len(rr)==8 and all(m==1 for _,m in raw)
    sol=[]
    for i,u in enumerate(rr):
        for a,r in combinations([y for j,y in enumerate(rr) if j!=i],2):
            if (3*u*u-4*u*(a+r)+6*a*r).is_zero():
                sol.append((u,a,r))
    assert len(sol)==1
    u,a,r=sol[0]
    rem=[w for w in rr if w!=u and w!=a and w!=r]
    assert len(rem)==5
    H3=(X-u)*(X-a)*(X-r)
    count=0; fail=0
    for b in rem:
        for z,w in combinations([y for y in rem if y!=b],2):
            J5=H3*(X-z)*(X-w)
            integ=sum((v*b**j*inv[j+2] for j,v in enumerate(J5.coeffs())),F.zero())
            count+=1
            if integ.is_zero():
                fail+=1
    assert count==30 and fail==0
    records.append((d,ext,count))

assert sorted(records)==[(1,4,30),(1,4,30),(2,3,30),(4,4,30),(4,10,30),
                         (5,4,30),(5,4,30),(6,6,30),(27,3,30),(29,4,30)]
print("Conic field degree, splitting extension multiplier, normalized masks:")
for v in sorted(records):
    print(*v)
print("All 300 padded second-outside degree-six masks are nonzero.")
