#!/usr/bin/env python3
"""Exact Jacobi stage-10 opening and stage-12 compatibility."""
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def main():
    p=103
    X=fmpq_poly([0,1])
    W=(X*(1-X))**8
    for _ in range(7):W=W.derivative()
    J,b=divmod(W,X*(1-X))
    assert b.is_zero() and J.degree()==7
    J/=J[7]
    V=(X*(1-X))**4
    for _ in range(3):V=V.derivative()
    J3,rem=divmod(V,X*(1-X))
    assert rem.is_zero() and J3.degree()==3
    J3/=J3[3]
    assert (X*(1-X)*J3).integral()==-X**2*(X-1)**2*(14*X*X-14*X+3)/84
    assert all((X*(1-X)*J3*X**j).integral()(1)==0 for j in range(3))
    F=fq_default_ctx(p,4,"w")
    K=fq_default_poly_ctx(F)
    x=K.gen()
    J=K([F(int(a.numerator))/F(int(a.denominator)) for a in J])
    roots=[a for a,t in J.roots() if t==1]
    assert all(a!=0 and a!=1 for a in roots)
    rats=[a for a,t in (14*x*x-14*x+3).roots() if t==1]
    assert all(a!=0 and a!=1 for a in rats)
    assert len(roots)==7 and len(rats)==2
    def I(f):
        return K([0]+[a*F(pow(k+1,-1,p)) for k,a in enumerate(f)])
    def ap(f,t=1):return I(f)(t)
    def invmat(G):
        n=len(G)
        G=[[K(a) for a in row]+[K(int(j==i)) for j in range(n)] for i,row in enumerate(G)]
        for j in range(n):
            i=next(i for i in range(j,n) if G[i][j]!=0)
            G[i],G[j]=G[j],G[i]
            a=G[j][j];G[j]=[f/a for f in G[j]]
            for i in range(n):
                if i!=j:
                    a=G[i][j];G[i]=[f-a*g for f,g in zip(G[i],G[j])]
        return [row[n:] for row in G]
    def gram(W):
        G=[[ap(W*x**(i+j)) for j in range(3)] for i in range(3)]
        B=invmat(G)
        rhs=[I(W*x**i) for i in range(3)]
        return [sum((a*f for a,f in zip(row,rhs)),K(0)) for row in B]
    def mom(C,k):return sum((a*F(pow(j+k+1,-1,p)) for j,a in enumerate(C)),K(0))
    first=gram(x*(x-1))
    cases=0
    for r in rats:
        C1=[a(r) for a in first]
        assert C1[2]!=0
        a1=ap(x,r)-mom(C1,1)
        d1=ap(x**6,r)-mom(C1,6)-a1
        C2=gram(x*(x-1)*(x-r))
        D1=I(x)-mom(C2,1)
        D2=I(x*x)-mom(C2,2)
        mu=(D2-D1)/(r*r-r)
        a2=D1-mu*r
        d2=I(x**6)-mom(C2,6)-a2-mu*r**6
        for xi in roots:
            Q,rem=divmod((1-x)*J,x-xi)
            assert rem.is_zero()
            Q=Q(1-(1-xi)*x)
            assert Q(r)!=0
            gate1=C2[2]*Q(r)-C1[2]*Q
            gate2=d2*Q(r)-d1*Q
            factor=x*(x-r)
            a,ra=divmod(gate1,factor)
            b,rb=divmod(gate2,factor)
            assert ra.is_zero() and rb.is_zero()
            assert a.degree()==b.degree()==5 and a[5]!=0 and b[5]!=0
            assert a.gcd(b).is_one()
            cases+=1
    assert cases==14
    print("exact rational beta-cubic primitive and fourteen fixed Jacobi/opening pairs")
    print("all deflated stage-12 gate pairs have degree five, unit leading coefficients, and gcd one")
if __name__=="__main__":main()
