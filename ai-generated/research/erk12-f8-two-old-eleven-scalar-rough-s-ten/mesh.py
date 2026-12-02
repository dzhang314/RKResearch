"""Exact quadratic t rank gate with one fixed rational extra label."""
from flint import fmpq,fmpq_poly,arb,ctx
from fractions import Fraction
from math import prod

def Q(x=0,y=1):
    p=Fraction(str(x).strip("()"))/Fraction(str(y).strip("()"))
    return fmpq(p.numerator,p.denominator)
def R(x=0,y=1):
    return arb(Q(x,y))
X=fmpq_poly([0,1])
J=lambda f,k=0:sum(v/(i+k+1)for i,v in enumerate(f))
def mesh(p,s,u,t,r,a,l):
    z,o=Q(0),Q(1)
    Y=[p,s,u,t,r,a,l,z,o]
    N=prod(X-y for y in Y)
    D=prod(X-y for y in Y[4:])
    K=J(N);assert K
    def params(b):
        w=X*X+b*X-(J(N,2)+b*J(N,1))/K
        g=[J(w*prod(X-x for j,x in enumerate(Y)if i!=j))for i in [1,2]]
        S,U=s/p,u/p
        y=X/p
        A=J((y**3/3-y**4/4)*D*w)
        B=J((y*y/2-y**3/3)*D*w)
        G=(S*g[0]-U*g[1])*A-(S*S*g[0]-U*U*g[1])*B
        return G,w,A,B,g
    P=sum(params(i)[0]*prod((X-j)/(i-j)for j in range(3)if i!=j)for i in range(3))
    assert P(3)==params(3)[0]
    return params,P
