"""Independent signed controls of the literal consecutive-fifth commutators."""
from fractions import Fraction as F
from itertools import product
import sys

def mv(A,v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]

def comm(T,Z,p):
    a=mv(T,p)
    b=mv(T,[x*y for x,y in zip(Z,p)])
    c=mv(T,a)
    return [x*y-v-u for x,y,v,u in zip(Z,a,b,c)]

def main():
    direct=sys.argv[1]=="direct"
    n=0
    for x,w,v,B,eps in product(map(F,(-3,-2,3,4)),map(F,(-3,-2,F(1,2),2)),
                               map(F,(-9,3,6)),map(F,(-11,7)),map(F,(-2,0,5))):
        q=x*x-4*x+1
        y=-x*(x+1)/q
        m=(x-2)*(2*x-1)
        mu=q/(10*m)
        phi0=-x*(x+1)/(5*m)
        k=6*(1-x)**2/(5*m)
        a0=phi0-y
        slope=1-(1+w)*(k+mu/w)
        if not slope:
            continue
        u=(y+(1+w)*a0)/slope
        if len(set((0,1,x,y,u,v)))!=6:
            continue
        alpha=lambda z:k*z+a0
        p3=lambda z:z*(z-1)*(z-x)
        p4=lambda z:(z-y)*p3(z)
        p5=lambda z:(z-u)*p4(z)
        L=lambda z:z**4/4-(x+1)*z**3/3+x*z*z/2
        J=lambda z:z**5/5-(1+x+y)*z**4/4+(x+y+x*y)*z**3/3-x*y*z*z/2
        K=lambda z:z**6/6-(1+x+y)*z**5/5+(x+y+x*y)*z**4/4-x*y*z**3/3
        A=lambda z:z-y-(1+w)*(alpha(z)+mu*z/w)
        eta=lambda z:(1+w)*mu*z/w
        d=w*(u-y)/(1+w)
        assert d==w*alpha(u)+mu*u and A(u)==0 and A(v)==slope*(v-u)!=0
        if a0:
            w0=-phi0/a0
            g0=3*x*x-7*x+3
            assert g0 and w0
            assert -y-(1+w0)*a0==0
            assert 2*g0*(1-(1+w0)*(k+mu/w0))==-(x*x-x+1)

        P=p4(v)
        S=L(v)+B
        S4=J(v)+alpha(v)*B
        assert S4==alpha(v)*S+mu*v*P
        b=(S4-eps*P)/(u-y)
        a=S-b-eps*p3(v)
        rhs3=(v-y-eps)*S-(1+w)*S4+w*eps*P
        rhs4=(v-u-d)*(S4-eps*P)-eps*S4
        if direct:
            wy,wu,wv=F(2),F(-3),F(5)
            T=[[0,0,0],
               [wu*(w*p4(u)-d*p3(u))/(wy*p3(y)),d,0],
               [wv*a/(wy*p3(y)),wv*b/(wu*p3(u)),eps]]
            zz=(y,u,v)
            def R(p):
                return [o*p(s) for o,s in zip((wy,wu,wv),zz)]
            assert mv(T,R(p3))[-1]/wv==S
            assert mv(T,R(p4))[-1]/wv==S4
            assert comm(T,zz,R(p3))[-1]/wv==rhs3
            assert comm(T,zz,R(p4))[-1]/wv==rhs4
            assert comm(T,zz,R(p5))[-1]/wv==-eps**2*p5(v)
        else:
            assert (v-y)*a+(v-u-w*(u-y))*b-eps*S==rhs3
            assert (v-u-d)*(u-y)*b-eps*S4==rhs4
        assert rhs3==A(v)*S+(eta(v)-eps)*(S-w*P)
        if rhs3==0:
            assert S!=w*P

        N=w*p4(u)-L(u)
        if N:
            z=(F(1),y,u)
            Bs=(-L(F(1)),-L(y),N)
            def J5(s):
                return K(s)-u*J(s)
            from math import prod
            h=sum(-J5(s)/a*prod((v-c)/(s-c) for c in z if c!=s) for s,a in zip(z,Bs))
            def t(B):
                e=(J5(v)+B*h)/p5(v)
                S=L(v)+B
                return A(v)*S+(eta(v)-e)*(S-w*P)
            assert t(1)+t(-1)-2*t(0)==-2*h/p5(v)
        n+=1
    print(f"{n} exact signed controls of the actual third/fourth/fifth commutators and the nondegenerate fifth row.")
    print("Consecutive fifth only: neither a zero diagonal nor a full exclusion is inferred.")

if __name__=="__main__":
    main()
