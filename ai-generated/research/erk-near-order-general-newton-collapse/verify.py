#!/usr/bin/env python3
"""Exact replay of mask and reversed-Newton support algebra."""
from fractions import Fraction as F
from math import factorial
import sympy as s

def check(a,b):
    assert s.expand(a-b)==0,(a,b)
def prod(seq):
    z=s.S.One
    for a in seq:z*=a
    return z
t,z=s.symbols("t z")
def tree_order(T):return 1+sum(map(tree_order,T))
def tree_fac(T):return tree_order(T)*prod(map(tree_fac,T))
def ext(T,n):
    for _ in range(n):T=(T,)
    return T
def bush(r):return ((),)*r
def moment(p,m,T):
    n=tree_order(T); assert n<=m
    return F(factorial(p)*factorial(n),factorial(n+p-m)*int(tree_fac(T)))
for p in range(5,21):
    for m in range(5,p+1):
        assert moment(p,m,bush(m-1))==factorial(m-1)
        for ell in range(3,m+1):
            for q in range(m-ell+1):
                for r in range(ell-1):
                    T=ext(bush(r),1)+((),)*q
                    assert tree_order(T)==q+r+2<=m
                    assert moment(p,m,T)==F(factorial(p),int(tree_fac(ext(T,p-m))))
    assert moment(p,5,ext(bush(1),1)+((),)*2)==12
print("All effective bush and numerator-moment grades and extension targets pass, p=5..20.")

# An independent exact rational family of arbitrary strictly lower matrices,
# not required to satisfy order conditions: identities under test are algebraic.
for m in range(5,11):
    N=m+1
    A=s.zeros(N)
    for i in range(N):
        for j in range(i):A[i,j]=i+j+2
    c=A*s.ones(N,1); C=s.diag(*c)
    alpha=s.Matrix([[i+1 for i in range(N)]])
    beta=alpha*A
    e2=s.eye(N)[:,1]
    assert beta[-1]==0 and len(set(c))==N and all(a!=0 for a in c[1:])
    P=prod(t-c[j]for j in range(1,m))
    G=s.cancel((P-P.subs(t,z))/(t-z))
    gb=0;ga=0
    for i in range(N):
        gb+=beta[i]*c[i]*G.subs(t,c[i])
        ga+=alpha[i]*c[i]*(c[i]-c[m])*G.subs(t,c[i])
    gb=s.expand(gb);ga=s.expand(ga)
    for i in range(1,m):
        K=prod(c[i]-c[j]for j in range(1,m)if j!=i)
        check(gb.subs(z,c[i]),beta[i]*c[i]*K)
        check(ga.subs(z,c[i]),alpha[i]*c[i]*(c[i]-c[m])*K)
        check((ga/((z-c[m])*gb)).subs(z,c[i]),alpha[i]/beta[i])
    check(sum(alpha[i]*c[i]*P.subs(t,c[i])for i in range(N)),alpha[m]*c[m]*P.subs(t,c[m]))

    # Reverse Newton coefficients computed exactly at the actual ratio data.
    interp=s.S.Zero; weighted=s.S.Zero
    for ell in range(m,2,-1):
        node=c[ell-1]
        g=prod(t-c[j]for j in range(ell,m))
        dd=s.cancel((alpha[ell-1]/beta[ell-1]-interp.subs(t,node))/g.subs(t,node))
        interp=s.expand(interp+dd*g)
        f=t*prod(t-c[j]for j in range(2,ell-1))
        denom=f.subs(t,c[1])
        gC=s.diag(*[g.subs(t,ci)for ci in c])
        fv=s.Matrix([f.subs(t,ci)for ci in c])
        # Exact support cancellation before any norm estimates.
        lhs=(beta*gC*A*e2)[0]
        rhs=(beta*gC*A*fv)[0]/denom
        check(lhs,rhs)
        weighted+=dd*lhs
    check(weighted,sum(alpha[i]*A[i,1]for i in range(2,m)))
    check(beta[1],weighted+alpha[m]*A[m,1])
print("Exact polynomial masks, smooth ratio interpolation, triangular support and column-two Newton identities pass for m=5..10.")

# First-five identity (8), independent of p and of approximate moments.
A=s.Matrix([[0,0,0,0,0],[2,0,0,0,0],[3,4,0,0,0],[5,6,7,0,0],[8,9,10,11,0]])
beta=s.Matrix([[2,3,5,7,11]])
c=A*s.ones(5,1);d=A*c;C=s.diag(*c)
u,v,k,w=c[1:];B=beta[4]*A[4,3];zz=A[3,2];D=d[2];E=d[3]
chi=(beta*A*A*d)[0];mu=(beta*A*d)[0]
c2=c.multiply_elementwise(c)
a=((beta*A*A*c2)[0]-u*mu)/chi
P=c2-u*c-a*d
pU=(beta*A*P)[0]
check(P[2],0);check(B*P[3],pU)
check((v-u)*beta[4]*(d[4]-A[4,1]*u),
      a*mu+pU-B*k*(k-v)-a*chi*beta[3]/B)
print("Fifth-row support identity passes independent exact replay.")
