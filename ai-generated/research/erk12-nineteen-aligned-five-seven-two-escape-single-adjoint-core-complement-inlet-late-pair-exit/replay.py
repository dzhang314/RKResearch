#!/usr/bin/env python3
import sympy as S
from math import factorial


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL: "+message)


def zero(expr, message):
    require(S.expand(expr) == 0, message)


x,z,z6,V,W = S.symbols("x z z6 V W")
r1=(z**2-V)/2
r2=(z**3-V)/3
r3=(z**4+(z-2)*V)/4
r4=z**5/5+(z*z+z-3)*V/5-W/5
K1=r4-4*r3+4*r2+W-(1-z)*V
K2=r4-(z6+3)*r3+(3*z6+2)*r2-2*z6*r1
zero(15*K1-((3*z*z+3*z-14)*V+12*W+3*z**5-15*z**4+20*z**3),
     "first compensated advance")
zero(K1+4*K2-(z-z6)*(z-2)*(V-z*z*(2-z)),
     "second compensated advance")
W7=-z**3*(3*z*z-15*z+20)/12
zero(K1.subs({V:0,W:W7}),"forward clean echo profile")
zero(W7/(-S.Rational(4,3))-z**3*(3*z*z-15*z+20)/16,
     "echo marker ratio")
print("exact harmonic advances and forward clean-echo ratio")

rho,m0=S.symbols("rho m0")
Hankel=S.Matrix([[m0,4+2*rho,6],[4+2*rho,6,8],[6,8,10]])
zero(Hankel.det()-(-4*m0+8+32*rho-40*rho*rho),
     "two-atom Hankel determinant")
print("exact two-atom Hankel determinant")

r=491; p,y=S.symbols('p y')
require(S.isprime(r),"good split prime")
D=132*y**5-330*y**4+300*y**3-120*y**2+20*y-1
B=S.Matrix(5,5,lambda i,j:S.Rational(factorial(i+1)*factorial(j+1),factorial(i+j+4)))
require(B.det()!=0,"anchored matrix invertible")
iv=B.inv()
moment=S.Matrix([S.Rational(1,(i+2)*(i+3)) for i in range(5)])
def mod(x):
    n,d=S.Rational(x).as_numer_denom()
    require(int(d)%r!=0,"fixed denominator unit")
    return (int(n)*pow(int(d),-1,r))%r
def pol(x):
    return S.Poly(x,p,modulus=r)
PI=pol(p); I=iv.applyfunc(mod); M=(iv*moment).applyfunc(mod)
Dmod=S.Poly(D,y,modulus=r)
roots=[x for x in range(r) if int(Dmod.eval(x))%r==0]
require(roots==[45,232,246,260,447] and Dmod.degree()==5,"complete split roots")
require(all(int(Dmod.diff().eval(x))%r for x in roots),"all fixed roots simple")
for k,xi in enumerate(roots):
    q=(1-xi)%r; u=q*pow(2,-1,r)%r
    require(q*u%r!=0,"nonzero reverse host and half")
    K=[int(v)%r for v in I*S.Matrix([pow(q,i,r) for i in range(1,6)])]
    P,rr=S.div(Dmod,S.Poly(y-q,y,modulus=r))
    require(rr.is_zero and P.degree()==4,"true reflected quartic")
    P0=int(P.eval(0)); Pq=int(P.eval(q));K1=K[0]
    require(P0*Pq*K1%r!=0,"quartic and left-null guards")
    rho=pol(1)+sum([pol(j*K[j-1])*PI**(j-1) for j in range(2,6)],pol(0))*pow(K1,-1,r)
    ell=[pol(1)-rho]+[pol(j)*PI**(j-1) for j in range(2,6)]
    muc=sum((ell[i]*int(M[i]) for i in range(5)),pol(0))
    E=PI*muc-10*rho*(rho-pol(1))
    d=[sum([pol(j*(K1*int(I[i,j-1])-K[j-1]*int(I[i,0])))*PI**(j-2) for j in range(2,6)],pol(0)) for i in range(5)]
    H=[sum([d[j+1]*pow(q,j-i,r) for j in range(i,4)],pol(0)) for i in range(4)]
    require(d[0]==-q*H[0] and all(d[j]==H[j-1]-q*H[j] for j in range(1,4))
            and d[4]==H[3],"exact scaled null-model division")
    h0=H[0]; hq=sum([H[j]*pow(q,j,r) for j in range(4)],pol(0))
    require(h0.degree()==hq.degree()==3 and S.gcd(h0,hq).degree()==0,
            "no simultaneous derivative loss")
    t=PI*pow(2,-1,r)
    n=3960*u*u*t*t-1320*u*u*t+132*u*u-1760*u*t*t+528*u*t-48*u+220*t*t-60*t+5
    l=10560*u*u*t*t-3960*u*u*t+440*u*u-3960*u*t*t+1320*u*t-132*u+440*t*t-132*t+12
    def homo(c):
        return sum([c[j]*n**j*l**(len(c)-1-j) for j in range(len(c))],pol(0))
    Q=homo(H)*((n-q*l)*P0*hq-n*Pq*h0)+q*homo([int(P.nth(j)) for j in range(5)])*hq*h0
    require(E.degree()==8 and Q.degree()==14 and S.gcd(E,Q).degree()==0,
            "full-degree exact gcd")
    q1=int(Q.eval(1))%r
    require(q1==[2,87,412,416,30][k],"gate evaluation")
    print(xi,q,K1,E.degree(),Q.degree(),q1,"coprime")
print("all fixed interior hosts: late both-fresh pair excluded")
