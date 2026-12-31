"""All-order real terminal quadrature with exterior nodes and exact Sturm checks."""
from fractions import Fraction as F
import sympy as S

X = S.symbols("x")

def moment(p, j):
    return S.Rational(1, j + 1) if j < p else S.S.Zero

def functional(p, q, shift=0):
    q = S.Poly(q, X)
    return sum(value * moment(p, powers[0] + shift) for powers, value in q.terms())

def candidate(p, r, T):
    d = p // 2
    f = p + r - 2 * d
    exterior = [-T * i for i in range(1, f + 1)]
    w = S.Poly(X * S.prod(1 - X / S.Integer(t) for t in exterior), X)
    moments = [functional(p, w, j) for j in range(2*d)]
    H = S.Matrix(d, d, lambda i, j: moments[i+j])
    rhs = S.Matrix([-moments[i+d] for i in range(d)])
    if not H.det():
        return None
    coeff = H.inv() * rhs
    P = S.Poly(X**d + sum(coeff[i]*X**i for i in range(d)), X)
    if P.eval(0) == 0 or any(P.eval(t) == 0 for t in exterior):
        return None
    if P.gcd(P.diff()).degree() != 0 or P.count_roots(-S.oo, S.oo) != d:
        return None
    Q = w*P
    assert Q.degree() == 1 + f + d
    assert all(functional(p, Q, j)==0 for j in range(d))
    return Q, P, exterior

def check(p, r):
    for T in [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]:
        ans = candidate(p, r, T)
        if ans is not None:
            return T, ans
    raise AssertionError((p, r))

if __name__ == "__main__":
    runs=[]
    for p in range(3,21):
        for r in range(7):
            T, (Q,P,E) = check(p,r)
            runs.append((p,r,T,Q.degree()))
            assert Q.degree() == 1 + r + (p+1)//2
        print(p, [(r,T,k) for pp,r,T,k in runs if pp==p], flush=True)
    print("Exact orthogonality and distinct real root replays:",len(runs))
    # For r=0, and for r=1 with p even, the shifted Hankel rank
    # meets the construction. For r=1 odd, test the sole smaller rule.
    for p in range(3,21):
        for r in (0,1):
            M = p+r
            n = (M+1)//2
            H = S.Matrix(n,n,lambda i,j: moment(p,i+j+1))
            assert H.det() != 0
            if r==1 and p%2:
                coeff = H.inv()*S.Matrix([-moment(p,j+n+1) for j in range(n)])
                P = S.Poly(X**n+sum(coeff[i]*X**i for i in range(n)),X)
                assert P.count_roots(-S.oo,S.oo)<n or P.eval(0)==0
    print("Exact minimal terminal widths for p=3..20, r=0,1: 36 cases")
