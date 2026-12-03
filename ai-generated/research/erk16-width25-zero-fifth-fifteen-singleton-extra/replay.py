#!/usr/bin/env python3
"""Paid reflected stage-order and Jacobi differential identities."""
from flint import fmpq, fmpq_mat, fmpq_poly, fmpz


def paid(value):
    assert value != 0
    for n in (value.numerator, value.denominator):
        assert all(p <= 16 for p, _ in abs(fmpz(n)).factor())


def main():
    X = fmpq_poly([0,1])
    beta = X*(1-X)
    f = beta**8
    for _ in range(7):
        f = f.derivative()
    J, r = divmod(f, beta)
    assert r.is_zero() and J.degree() == 7
    paid(J[7])
    J /= J[7]
    assert beta*J.derivative().derivative()+2*(1-2*X)*J.derivative()+70*J == 0
    paid(J(0))
    paid(J(1))
    cubic = X**3-fmpq(12,7)*X**2+fmpq(6,7)*X-fmpq(4,35)
    assert all((X*cubic*X**k).integral()(1) == 0 for k in range(3))
    paid(fmpq_mat([[fmpq(1,i+j+1) for i in range(4)] for j in range(4)]).det())
    paid(fmpq_mat([[fmpq(1,i+j+2) for i in range(3)] for j in range(3)]).det())
    print("monic beta degree seven: exact differential identity and paid nonzero endpoints")
    print("paid four-row ordinary Gram and weight-X cubic Gram; cubic X^3-12X^2/7+6X/7-4/35")


if __name__ == "__main__":
    main()
