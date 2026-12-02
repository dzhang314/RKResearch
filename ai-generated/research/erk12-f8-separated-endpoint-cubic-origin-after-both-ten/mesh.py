"""Exact rational early read ratios and five-root Jacobi Gram mesh."""
from fractions import Fraction as Fr
from itertools import combinations
from math import prod
from flint import arb, fmpq, fmpq_mat, fmpq_poly, ctx
from kernel import *
ctx.prec=920
o,z=arb(1),arb(0)
def Q(n=0,d=1):
    c=Fr(n)/d
    return arb(fmpq(c.numerator,c.denominator))
def guard(u):assert 0 not in u,u
def eq(u):
    assert 0 in u and abs(u)<Q('1e-91'),u
def raft(v):
    return fmpq_mat([[str(x)for x in row]for row in v])
def rat_solve(A,b):
    x=raft(A).solve(raft([[v]for v in b]))
    ans=[Fr(str(x[i,0]))for i in range(len(b))]
    assert [dot(a,ans,Fr(0))for a in A]==b
    return ans

def exact_ratios():
    s,t,q,x=Fr(2,3),Fr(1,3),Fr(3,2),Fr(1,10)
    D=(q*t-s)**2+2*q*(s-t)**2
    assert D
    w=(q*t-s)*(q*t*t-s*s)/D
    c=(1/q-1)/(t-s);a=1-c*s
    P=lambda f,x:f(s)*x*(x-t)/(s*(s-t))+q*f(t)*x*(x-s)/(t*(t-s))
    G=lambda x:(s+t)*x**3/3-s*t*x*x/2-x**4/4
    H=lambda x:a*x*x/2+c*x**3/3
    g=P(H,w)/H(w)
    assert g and g*G(w)==P(G,w)
    u0=[s,t,w]
    R=rat_solve([[u**j for j in range(3)]for u in u0],[Fr(1),1/q,1/g])
    N=lambda y:sum((v*y**(j+2)/(j+2)for j,v in enumerate(R)),Fr(0))
    h=P(N,x)/N(x)
    assert h and h*ev(R,x,Fr(0))!=1
    assert (w,g,h)==(Fr(5,39),Fr(169,70),Fr(33650,12519))
    return [s,t,w,x],[Fr(1),q,g,h]

def gram():
    X,g=exact_ratios()
    c=[v/prod(t-w for j,w in enumerate(X)if j!=i)for i,(t,v)in enumerate(zip(X,g))]
    moments=[sum(v*u**j for v,u in zip(c,X))for j in range(5)]
    M=[[Fr(1,i+j+3)-Fr(1,i+j+2)for j in range(5)]for i in range(5)]
    assert raft(M).det()
    A=rat_solve(M,moments)
    eps=Fr(1,10000000)
    J5=[Fr(o,132)for o in [-1,20,-120,300,-330,132]]
    W=[c+eps*a for c,a in zip(J5,A+[Fr(0)])]
    E=nodal(X,Fr)
    K=[Fr(0),Fr(-1),Fr(1)]
    full=mul(K,mul(E,W,Fr(0)),Fr(0))
    assert integ(full,Fr)==0
    for i,r in enumerate(X):
        si=mul(K,mul(nodal(X[:i]+X[i+1:],Fr),W,Fr(0)),Fr(0))
        assert integ(si,Fr)==eps*g[i]
    return X,g,W

def mesh(verbose=True):
    X,gg,W=gram()
    K=fmpq_poly([fmpq(v.numerator,v.denominator)for v in W])
    assert K.degree()==5 and K.leading_coefficient()==1
    roots=[]
    for a,b in ((40,45),(225,235),(470,480),(720,730),(910,920)):
        l,h=fmpq(a,1000),fmpq(b,1000); f,g=K(l),K(h)
        assert f*g<0
        for _ in range(447):
            m=(l+h)/2;v=K(m)
            assert v
            if v*f>0:l,f=m,v
            else:h,g=m,v
        assert h-l<fmpq(1,10**134)
        roots.append(arb(arb((l+h)/2),arb((h-l)/2)))
    s,t,w,x=map(Q,X)
    # The third Jacobi-like physical root is the old scale and last scalar mate.
    a=roots[2]
    T=[s,t,z,w,x]+roots[:2]+roots[3:]+[a,o]
    assert len(T)==11
    g=[integ(nodal(T[:i]+T[i+1:],Q),Q)for i in range(11)]
    for v in g:guard(v)
    for i,v in zip((0,1,3,4),gg):eq(g[i]-Q(v)/Q(10000000))
    b=[v/ev(nodal(T[:i]+T[i+1:],Q),t,z)for i,(v,t) in enumerate(zip(g,T))]
    assert all(abs(v)>Q('1e-7')for v in b)
    assert min(abs(u-v)for u,v in combinations(T,2))>Q('.028')
    for j in range(12):eq(dot(b,[v**j for v in T],z)-o/(j+1))
    if verbose:
        print('Exact early s,t,w,x ratios [1,3/2,169/70,33650/12519], true 5 by 5 Gram pivot and exact nodal moment')
        print('Five interior simple real roots by disjoint rational signs; every scalar gap >.028; all 12 exact scalar moments')
        print('Scalar weight signs, positive then negative:',sum(v>0 for v in b),sum(v<0 for v in b))
    return a,T,g,b
if __name__=='__main__':mesh()
