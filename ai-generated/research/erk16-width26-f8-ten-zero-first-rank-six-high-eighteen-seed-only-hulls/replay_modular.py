from itertools import combinations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
Xq = fmpq_poly([0, 1])
Kq = {
    6: fmpq_poly([1, -27, 225, -825, 1485, -1287, 429]) / 429,
    7: fmpq_poly([-1, 35, -385, 1925, -5005, 7007, -5005, 1430]) / 1430,
}
def mod(x):
    return int(x.p)*pow(int(x.q),-1,p) % p
K = {j: R([mod(x) for x in f.coeffs()]) for j,f in Kq.items()}
contexts = {}
def roots(P):
    _, fac = P.factor()
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, e in fac))
    if deg not in contexts:
        fc = fq_default_ctx(p, deg)
        contexts[deg] = (fc, fq_default_poly_ctx(fc))
    F, FP = contexts[deg]
    rr = [(a, m) for a, m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr) == P.degree() and all(m == 1 for a, m in rr)
    return F, FP, [a for a, m in rr]

def ordinary_hull(F, FP, rr, indices):
    J = FP.one()
    for j in indices:
        J *= FP([-rr[j], F.one()])
    return J

def base_field(a):
    vals = [int(v) for v in a.to_list()]
    assert all(v == 0 for v in vals[1:])
    return vals[0] if vals else 0

def integral_normalized(F, P, a, shift):
    return sum((v * a**j * pow(j+shift, -1, p) for j, v in enumerate(P.coeffs())), F.zero())


def norm7(P,d,origin):
    ans=roots(P)
    if ans is None:return None
    F,FP,rr=ans
    out=[F.one() for _ in range(2 if origin=="offseed" else 3)]
    for S in combinations(range(7),d):
        J=ordinary_hull(F,FP,rr,S)
        for i,a in enumerate(rr):
            if i in S:continue
            L=integral_normalized(F,J,a,2)
            out[0]*=L
            if origin=="offseed":
                Q=FP.one()
                for j in S:Q*=FP([a-rr[j],1-a])
                M=sum((v*pow((k+1)*(k+2),-1,p) for k,v in enumerate(Q.coeffs())),F.zero())
                out[1]*=M
            else:
                M=integral_normalized(F,J,a,3)
                out[1]*=M
                out[2]*=L+M
    return [base_field(a) for a in out]

def interpolate(xs,ys):
    X=R.gen()
    h,basis=R.zero(),R.one()
    for x,y in zip(xs,ys):
        a=(y-int(h(x)))*pow(int(basis(x)),-1,p)%p
        h+=a*basis
        basis*=X-x
    return h

if __name__ == "__main__":
    assert fmpz(p).is_prime()
    for j,Q in Kq.items():
        assert Q.degree()==j and Q[j]==1
        for k in range(j):
            assert sum(v/((i+k+2)*(i+k+3)) for i,v in enumerate(Q.coeffs()))==0
    for d,origin,count in [(4,"offseed",2),(3,"seed",3)]:
        bound=2*d*comb(6,d)
        xs,ys=[],[[] for _ in range(count)]
        for t in range(p):
            vals=norm7(K[7]+t*K[6],d,origin)
            if vals is None:continue
            xs.append(t)
            for j,v in enumerate(vals):ys[j].append(v)
            if len(xs)==bound+1:break
        assert len(xs)==bound+1
        PP=[interpolate(xs,y) for y in ys]
        GG=PP[0]
        for P in PP[1:]:GG=GG.gcd(P)
        assert [P.degree() for P in PP]==[120]*count and GG==1
        print(f"one-parameter quartic ({origin} origin): {count} full degrees 120, gcd 1")
