"""Exact rank and annihilator checks for a rational-clock weighted square circuit."""
from math import prod
from random import Random
from sympy import Matrix, Symbol, Poly
from sympy.polys.matrices import DomainMatrix

def fall(m,j):
    return prod(range(m-j+1,m+1)) if j<=m else 0

def eval_monomial(m,j,k,x):
    return fall(m,j)*x**(m-j+k) if m>=j else 0

def lower_matrix(d,weights):
    L=d*(d+1)//2
    return Matrix([[sum(w*eval_monomial(m,j,k,x)
                        for x,w in enumerate(weights,1))
                    for j in range(d) for k in range(j+1)]
                   for m in range(L)])

def birkhoff_matrix(d):
    L=d*(d+1)//2
    # The unique highest-count Cauchy-Binet selection.
    return Matrix([[eval_monomial(m,j,0,x)
                    for j in range(d) for x in range(1,j+2)]
                   for m in range(L)])

def check(d):
    L=d*(d+1)//2
    assert birkhoff_matrix(d).det(method='domain-ge')!=0
    # Geometric weights are the polynomial perturbation of Birkhoff interpolation.
    geometric=[2**i for i in range(d)]
    assert lower_matrix(d,geometric).det(method="domain-ge")!=0
    rng=Random(d)
    for _ in range(100):
        weights=[rng.randrange(1,d+2) for i in range(d)]
        M=lower_matrix(d,weights)
        if M.det(method='domain-ge')!=0: break
    else: raise AssertionError(d)
    z=Symbol('z')
    cols=[]
    for t in range(2):
        roots=range(1+t*d,1+(t+1)*d)
        U=Poly(prod(z-x for x in roots),z)
        assert U.LC()==1
        coeff=[U.nth(k) for k in range(d+1)]
        rhs=Matrix([-sum(w*sum(coeff[k]*eval_monomial(m,d,k,x) for k in range(d+1))
                         for x,w in enumerate(weights,1))
                    for m in range(L)])
        cols.append(rhs)
    R=Matrix.hstack(*cols)
    N,den=DomainMatrix.from_Matrix(M).solve_den(DomainMatrix.from_Matrix(R))
    assert M*N.to_Matrix()==int(den)*R
    return weights

if __name__=='__main__':
    for d in range(2,11):
        print(d,check(d),flush=True)
    print("9 exact Birkhoff determinants, 18 rational annihilator identities")
