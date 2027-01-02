"""Exact controls for the quantitative sparse-output-row formula."""
from fractions import Fraction as F
from math import comb, factorial
from random import Random

def product(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

def moment(a, c=F(1)):
    return sum(x * c**(i+1) / (i+1) for i, x in enumerate(a))

def roots(rs):
    p = [F(1)]
    for r in rs:
        p = product(p, [-r, F(1)])
    return p

def norm(k, eps):
    # Independently solve the monic orthogonality equations.
    def ip(i, j):
        n = i+j
        return F(1, n+1) - (F(1, n+2) if eps else 0)
    mat = [[ip(i,j) for j in range(k)] + [-ip(i,k)] for i in range(k)]
    for i in range(k):
        pivot = mat[i][i]
        mat[i] = [x/pivot for x in mat[i]]
        for j in range(k):
            if j != i:
                z = mat[j][i]
                mat[j] = [a-z*b for a,b in zip(mat[j],mat[i])]
    q = [row[-1] for row in mat] + [F(1)]
    assert all(sum(q[j]*ip(i,j) for j in range(k+1)) == 0 for i in range(k))
    return sum(q[i]*q[j]*ip(i,j) for i in range(k+1) for j in range(k+1))

def main():
    rng = Random(524)
    count = 0
    for eps in [0,1]:
        for k in range(1,13):
            m = 2*k+eps
            mu = F(1,(m+1)*comb(m,k)**2)
            assert norm(k,eps) == mu
            assert mu == F(factorial(k)*factorial(k+eps),factorial(m+1)*comb(m,k))
            for _ in range(40):
                c = F(rng.randrange(21),20)
                rs = [F(rng.randrange(21),20) for _ in range(k)]
                ns = rs + ([c] if eps else [])
                raw = [rng.randrange(1,10) for _ in ns]
                w = [c * a/sum(raw) for a in raw]
                p = roots(rs+rs+([c] if eps else []))
                I = (-1)**eps * moment(p,c)
                e = [sum(a*x**r for a,x in zip(w,ns))-c**(r+1)/(r+1) for r in range(m+1)]
                assert e[0] == 0
                assert all(abs(x) <= 1 for x in e)
                assert (-1)**eps*I + sum(a*b for a,b in zip(p,e)) == 0
                assert mu*c**(m+1) <= I <= 1
                assert all(0 <= (-1)**(m-r)*p[r] <= comb(m,r) for r in range(m+1))
                assert I**2 <= (2**m-1)*sum(comb(m,r)*e[r]**2 for r in range(1,m+1))
                count += 1
            H = 2**(m-1)-1
            L = mu/(m+2)
            lower = L**2/(H**2+2*L*(1+H))
            print(f"k={k:2} eps={eps} minimum negative mass >= {float(lower):.5g}")
    print(f"{count} exact row checks; 24 independent Gram norm checks")

if __name__ == "__main__":
    main()
