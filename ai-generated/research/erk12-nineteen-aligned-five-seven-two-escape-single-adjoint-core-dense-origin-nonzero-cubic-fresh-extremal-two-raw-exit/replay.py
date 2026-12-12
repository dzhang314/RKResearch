#!/usr/bin/env python3
import sympy as S, flint as F
t,z,u,x=S.symbols("t z u x")
def rat(a):return S.factor(S.cancel(a))
s=(12*z-28)/(5*z-12)
rho=rat((2-z)*(2-s)/(z*s))
Rc=rat(u*u*(2-u)-4*(u-1)*(u-z)*(u-s)/((2-z)*(2-s)))
assert rat(Rc.subs(u,0)*rho-4)==0 and rat(Rc.diff(u).subs(u,2)-2)==0
p=2*t
BJ=S.Matrix(5,5,lambda i,j:S.factorial(i+1)*S.factorial(j+1)/S.factorial(i+j+4))
d=S.Matrix([[j*p**(j-1)-(rho if j==1 else 0)for j in range(1,6)]])*BJ.inv()
mu=[rat((d*S.Matrix([S.factorial(i+1)*S.factorial(j)/S.factorial(i+j+2)for i in range(5)]))[0])for j in range(7)]
psi0=rat(sum(d))
def integ(P):
    poly=S.Poly(S.expand(P),u)
    return rat(sum(mj*mu[i]/t**i for (i,),mj in poly.terms()))
F1=integ(u*(u-2)*Rc)
F0=rat(integ((u-2)*Rc)+2*Rc.subs(u,0)*psi0/42)
def J(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def f(x):return x*x*(2-x)
def k(x):return x*x*(x-1)*(3*x-7)/3
S0=-3*J(2*t)/4
def card(ns,a):return S.prod(s-b for b in ns if b!=a)/S.prod(a-b for b in ns if b!=a)
m=sum(m0*card([1,2,z],a) for a,m0 in zip([1,2,z],[J(t),-J(2*t)/4,(J(t*z)-S0*k(z))/f(z)]))
H=rat(J(t*s)-f(s)*m-S0*k(s))

def sat(P,B):
    while True:
        d,r=divmod(P,B)
        if r:return P
        P=d
C=F.fmpz_mpoly_ctx.get(["t","z"]);t0,z0=C.gens()
def asz(P):
    q=S.Poly(S.fraction(P)[0],t,z).clear_denoms()[1].primitive()[1]
    return C.from_dict({k:int(v) for k,v in q.terms()})
def u0(P):
    q=P.to_dict()
    return F.fmpz_poly([q.get((i,0),0)for i in range(P.degrees()[0]+1)])
AA,BB,HH=map(asz,[F0,F1,H])
# Guarded z factors, including s=z, s=0, s=1, s=2 and scale.
gds=[z0,z0-1,z0-2,5*z0-12,3*z0-7,7*z0-16,5*z0*z0-24*z0+28]
for q in gds:
 AA=sat(AA,q);BB=sat(BB,q);HH=sat(HH,q)
assert (AA.degrees(),BB.degrees(),HH.degrees())==((6,4),(5,4),(5,5))
A=u0(AA.resultant(BB,"z"));B=u0(AA.resultant(HH,"z"));D=u0(BB.resultant(HH,"z"))
assert (A.degree(),B.degree(),D.degree())==(30,36,25)
g=A.gcd(B).gcd(D)
assert g.degree()==2 and g==g[2]*F.fmpz_poly([0,0,1])
print("two-raw fresh moment projections 30,36,25 have exact common factor only t squared")
