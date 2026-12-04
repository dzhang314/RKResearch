# Exact characteristic-zero certificate for the lower q=2 quartic chart.
from flint import fmpq, fmpq_mpoly_ctx
from itertools import combinations

R = fmpq_mpoly_ctx.get(("a", "z", "u"))
a, z, u = R.gens()
Z, O = R.constant(0), R.constant(1)

def poly_mul(P, Q):
    out = [Z]*(len(P)+len(Q)-1)
    for i, p in enumerate(P):
        for j, q in enumerate(Q):
            out[i+j] += p*q
    return out

def det(A):
    n = len(A)
    prev, sign = O, 1
    M = [row[:] for row in A]
    for k in range(n-1):
        i = next((i for i in range(k,n) if M[i][k]), None)
        if i is None:
            return Z
        if i != k:
            M[i], M[k] = M[k], M[i]
            sign = -sign
        P = M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                Q = P*M[i][j]-M[i][k]*M[k][j]
                assert Q % prev == 0
                M[i][j] = Q // prev
            M[i][k] = Z
        prev = P
    return sign*M[-1][-1]

def power_u_split(P):
    T = [Z, Z]
    for (i,j,k), c in P.terms():
        assert k <= 1
        T[k] += c*a**i*z**j
    return T

def matrix(L, z_):
    # L lists coefficients of the normalized quartic in X/a.
    F = poly_mul(L, [z_, -(1+z_), 1])
    M = [[sum(F[k]*a**(6-k)/((i+j+k+2)*(i+j+k+3)) for k in range(7))
          for j in range(3)] for i in range(6)]
    return [[power_u_split(P)[0] for P in row] + [power_u_split(P)[1] for P in row]
            for row in M]

def wedge_certificates(M):
    for I in ((0,1,2,3,4), (0,1,2,3,5)):
        C = [(-1)**j*det([[M[i][k] for k in range(6) if k!=j] for i in I]) for j in range(6)]
        for i, j in combinations(range(3),2):
            yield C[i]*C[j+3]-C[j]*C[i+3]

def normalized_quartic(U,V):
    return [fmpq(2,5)*U+fmpq(3,10)*V+fmpq(3,7),
            -fmpq(6,5)*(U+V)-fmpq(8,7), V, U, O]

def exceptional():
    z_ = fmpq(3,4)
    M = matrix(normalized_quartic(-fmpq(5,2),u),z_)
    P = det(M)
    assert P.degrees() == (27,0,0)
    for W in wedge_certificates(M):
        P = P.gcd(W)
    assert P == a**9
    print("exception z=3/4: determinant degree 27, common gcd a^9", flush=True)

def main():
    D = 84*z-63
    V = -(70*z*z+56*z-84)*u-(60*z**3+50*z*z+40*z-90)
    L = [D*c0 + V*(c1-c0) for c0,c1 in zip(normalized_quartic(u,Z),normalized_quartic(u,O))]
    M = matrix(L,z)
    P, nuisance = det(M), a**9*(4*z-3)**3
    assert P.degrees() == (27,18,0) and P % nuisance == 0
    P //= nuisance
    assert P.degrees() == (18,15,0)
    print("generic determinant after removing a^9(4z-3)^3: bidegree (18,15)", flush=True)

    degrees = []
    G = Z
    for W in wedge_certificates(M):
        assert W
        while W % a == 0:
            W //= a
        while W % (4*z-3) == 0:
            W //= 4*z-3
        assert W.degrees() == (40,25,0)
        E = P.resultant(W,"z")
        degrees.append(E.degrees()[0])
        G = G.gcd(E)
        print(f"projection {len(degrees)}: degree {degrees[-1]}, running gcd degree {G.degrees()[0]}", flush=True)
    assert degrees == [914,920,926,914,920,926]
    assert G == a**124
    print("generic common projection gcd a^124", flush=True)

if __name__ == "__main__":
    exceptional()
    main()
