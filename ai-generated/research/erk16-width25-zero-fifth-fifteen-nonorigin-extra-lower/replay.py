#!/usr/bin/env python3
"""Exact nonorigin Jacobi upper primitive and its exceptional residues."""
from flint import fmpq_poly, fmpz, nmod_poly


def main():
    Y=fmpq_poly([0,1])
    beta=Y*(1-Y)
    f=beta**8
    for _ in range(7):
        f=f.derivative()
    J,rem=divmod(f,beta)
    assert rem.is_zero() and J.degree()==7
    J/=J[7]
    H=fmpq_poly()
    for k in range(1,8):
        for l in range(k):
            m=k-1-l
            H+=J[k]*Y**l*((1-Y**(m+1))/(m+1)-(1-Y**(m+2))/(m+2))
    assert H.degree()==8
    for f in (J,H):
        for a in f:
            assert all(p<=16 for p,_ in fmpz(a.denominator).factor())
    R=J.resultant(H)
    observed=[(int(p),int(e)) for p,e in abs(fmpz(R.numerator)).factor()]
    assert observed==[(17,2),(31,1),(163,1),(953,2),(1327,2)]
    assert all(p<=16 for p,_ in fmpz(R.denominator).factor())
    expected={17:[2,16,1],31:[15,1],163:[81,1],953:[138,952,1],1327:[307,1326,1]}
    for p,g in expected.items():
        def mod(f):
            return nmod_poly([int(a.numerator)*pow(int(a.denominator),-1,p)%p for a in f],p)
        assert [int(a) for a in mod(J).gcd(mod(H))]==g
    print("Jacobi upper primitive: only paid resultant primes 17^2,31,163,953^2,1327^2")
    print("exact monic exceptional gcd coefficients in rising order:", expected)


if __name__=="__main__":
    main()
