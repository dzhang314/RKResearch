#!/usr/bin/env python3
"""Paid beta Jacobi simplicity, endpoint and mass identities."""
from flint import fmpq, fmpq_poly, fmpz


def main():
    X=fmpq_poly([0,1])
    beta=X*(1-X)
    f=beta**8
    for _ in range(7):
        f=f.derivative()
    J,rem=divmod(f,beta)
    assert rem.is_zero() and J.degree()==7
    assert all(p<=16 for p,_ in abs(fmpz(J[7].numerator)).factor())
    J/=J[7]
    assert J(0)==-fmpq(1,1430) and J(1)==fmpq(1,1430)
    assert J(1-X)==-J
    assert all((beta*J*X**j).integral()(1)==0 for j in range(7))
    assert beta*J.derivative().derivative()+2*(1-2*X)*J.derivative()+70*J==0
    assert ((1-X)*J).integral()(1)/J(0)==fmpq(1,72)
    assert (X*J).integral()(1)/J(1)==fmpq(1,72)
    print("paid beta Jacobi ODE, orthogonality, nonzero endpoints and both 1/72 endpoint masses")


if __name__=="__main__":
    main()
