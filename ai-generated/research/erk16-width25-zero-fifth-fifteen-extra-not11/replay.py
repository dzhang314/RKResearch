#!/usr/bin/env python3
"""Exact one-provider opening and stage-eleven obstruction."""
from flint import fmpq, fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def qdet(rows):
    if len(rows)==1:
        return rows[0][0]
    return sum(((-1)**j*a*qdet([row[:j]+row[j+1:] for row in rows[1:]])
                for j,a in enumerate(rows[0])),fmpq_poly())


def main():
    p=103
    X=fmpq_poly([0,1])
    W=(X*(1-X))**8
    for _ in range(7):W=W.derivative()
    J,b=divmod(W,X*(1-X))
    assert b.is_zero() and J.degree()==7
    J/=J[7]
    M=[[fmpq(1,j+k+3)-X*fmpq(1,j+k+2) for k in range(4)] for j in range(3)]
    M+=[[-X**(k+3)*fmpq(1,(k+2)*(k+3)) for k in range(4)]]
    opening=98*X**4-224*X**3+189*X**2-70*X+10
    assert qdet(M)==X**3*(X-1)**2*opening/127008000
    F=fq_default_ctx(p,12,"w")
    K=fq_default_poly_ctx(F)
    x=K.gen()
    J=K([F(int(a.numerator))/F(int(a.denominator)) for a in J])
    roots=[a for a,t in J.roots() if t==1]
    assert all(a!=0 and a!=1 for a in roots)
    O=K([int(a) for a in opening])
    rats=[a for a,t in O.roots() if t==1]
    assert all(a!=0 and a!=1 for a in rats)
    assert len(roots)==7 and len(rats)==4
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
    cases=0
    for r in rats:
        C1=[a(r) for a in gram(x*(x-r))]
        assert C1[2]!=0
        h1=(mom(C1,1)-ap(x,r))/r
        d1=ap(x**6,r)-mom(C1,6)+h1*r**6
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
    assert cases==28
    print("exact one-provider quartic and twenty-eight fixed Jacobi/opening pairs")
    print("all deflated stage-12 gate pairs have degree five, unit leading coefficients, and gcd one")
if __name__=="__main__":main()
