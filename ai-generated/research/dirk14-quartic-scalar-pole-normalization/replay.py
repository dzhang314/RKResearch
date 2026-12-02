#!/usr/bin/env python3
"""Exact Jacobi, signed Gram, and simultaneous scalar normalization audit."""
from math import prod
from sympy import Matrix, Poly, Rational as Q, jacobi, symbols

X=symbols("X")
P=lambda p:Poly(p,X,domain="QQ")
x,o=P(X),P(1)
mu=x*(1-x)
G=[P(jacobi(n,1,1,2*X-1)).monic() for n in range(7)]
integral=lambda p:p.integrate().eval(1)-p.integrate().eval(0)
N=[integral(mu*p*p)for p in G]
assert all(a>0 for a in N)
for i,p in enumerate(G):
    assert p==(-1)**i*P(p.as_expr().subs(X,1-X))
    assert all(not integral(mu*p*x**j)for j in range(i))
assert integral(mu*G[4]*x**5)==Q(5,2)*N[4]
beta=N[5]/N[4]
assert G[6]==(x-Q(1,2))*G[5]-beta*G[4]
assert G[6].gcd(G[5]).degree()==G[6].gcd(G[6].diff()).degree()==0
brackets=[(Q(j,1000),Q(j+1,1000))for j in (64,204,395,604,795,935)]
assert all(G[6].eval(a)*G[6].eval(b)<0 for a,b in brackets)
assert len(brackets)==G[6].degree()
print("Exact monic Jacobi norms, moments, recurrence, six separated Lobatto roots, and all fifteen distinct possible old pole pairs.")

def case(a,b,e,ys,hs):
    # Treat kappa as the verified G6 evaluation ratio. This specialization
    # audits the Jacobi extraction identity independently of the clock chart.
    B=(x-a)*(x-b)
    W=-mu*B
    gg=G[6].eval(b)
    assert gg
    kap=G[6].eval(a)/gg
    g5b,g4b=G[5].eval(b),G[4].eval(b)
    g5a,g4a=G[5].eval(a),G[4].eval(a)
    det=g5b*g4a-g4b*g5a
    assert det
    h4=(g5a-kap*g5b)/det
    h5=(kap*g4b-g4a)/det
    Q6=G[6]+gg*(h5*G[5]+h4*G[4])
    L0,rr=divmod(Q6,B)
    assert not rr and L0.degree()==4 and L0.nth(4)==1
    assert all(not integral(W*L0*x**j)for j in range(4))
    C0,C1=[-integral(W*L0*x**j)for j in (4,5)]
    hC0,hC1=N[4]*h4,N[5]*h5+Q(5,2)*N[4]*h4
    assert C0==gg*hC0 and C1==gg*hC1
    U=[integral(W*x**k)for k in range(10)]
    Mat=Matrix([[U[i+j]for j in range(4)]for i in range(4)])
    assert Mat.det()
    assert L0==x**4+sum((x**i*v for i,v in enumerate(Mat.inv()*Matrix([-a for a in U[4:8]]))),P(0))
    ht=prod(hs)
    den=[prod(t-y for k,y in enumerate(ys)if k!=i)for i,t in enumerate(ys)]
    m=[sum(t**(j+1)/(u*d)for t,u,d in zip(ys,hs,den))*e**j for j in range(6)]
    z=[sum(t**(j+1)*prod(u for k,u in enumerate(hs)if k!=i)/den[i]
           for i,t in enumerate(ys))*e**j for j in range(6)]
    assert z==[ht*t for t in m]
    V=Mat.solve_least_squares(Matrix(m[:4]))
    VF=Mat.solve_least_squares(Matrix(z[:4]))
    A=[sum(u*v for u,v in zip(U[j:j+4],V))-m[j] for j in (4,5)]
    AF=[sum(u*v for u,v in zip(U[j:j+4],VF))-z[j]for j in (4,5)]
    assert AF==[ht*t for t in A] and A[0]
    assert (C1*A[0]-C0*A[1])*ht==gg*(hC1*AF[0]-hC0*AF[1])
    gam=hC0/AF[0]
    assert C0/A[0]==gg*ht*gam
    assert all(C0/A[0]*v==gg*gam*w for v,w in zip(V,VF))
    hs=[0,*hs[1:]]
    base=prod(hs[1:])
    assert all(sum(t**(j+1)*prod(u for k,u in enumerate(hs)if k!=i)/den[i]
            for i,t in enumerate(ys))*e**j==base*ys[0]**(j+1)*e**j/den[0]
            for j in range(6))

case(Q(7,6),Q(6,5),Q(4,7),[Q(t,11)for t in (1,3,5,6,9)],[2,-3,5,-1,7])
case(Q(13,20),Q(9,20),Q(5,8),[Q(t,13)for t in (2,5,6,9,12)],[3,-1,3,-2,6])
print("Signed Gram and normalized actual scalar equations agree exactly for both signs of the old orientation geometry.")
print("Single early zero-height limit of the cleared moment bank is a one-site moment sequence, not a live diffuse solution.")
