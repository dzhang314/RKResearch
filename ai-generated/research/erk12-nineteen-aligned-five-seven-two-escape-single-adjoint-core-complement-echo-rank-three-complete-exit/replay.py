#!/usr/bin/env python3
import flint as F
import sympy as S

def check(ok, label):
    if not ok:
        raise SystemExit("FAIL: " + label)
def primitive(P):
    return S.Poly(P,h,t,z,y).clear_denoms()[1].primitive()[1].as_expr()
def exact_div(P,Q,*args):
    return S.Poly(P,*args).exquo(S.Poly(Q,*args)).as_expr()

x,h,t,z,y,M,p,r=S.symbols("x h t z y M p r")
coef=[-1,20,-120,300,-330,132]
D=lambda X:sum(v*X**j for j,v in enumerate(coef))
def J5(X):
    return X*sum(coef[j]*sum(X**i*h**(j-1-i) for i in range(j)) for j in range(1,6))
def J(f):
    P=S.Poly(f,x)
    return sum(P.nth(i)*x**(i+1)/S.Integer(i+1) for i in range(P.degree()+1))
g=(1-x)**2*(x-h)**2
ghost=S.rem(S.integrate(g*J(J5(x)),(x,0,1)),D(h),h)
check(S.expand(12600*ghost-(1320*h**4-2970*h**3+2285*h**2-681*h+60))==0,
      "genuine ghost advance integral")
check(S.Poly(ghost,h).gcd(S.Poly(D(h),h)).degree()==0,"nonzero at every fixed host")
mu=lambda j:j*(r**(j-1)-M*p**(j-1))
v=[mu(j+3)-(p+r)*mu(j+2)+p*r*mu(j+1) for j in range(1,4)]
check(S.expand(v[0]*v[2]-v[1]**2-M*(r-p)**4*r*r*p*p)==0,"rank-one obstruction")
print("exact nonzero ghost advance at all five hosts and the true one-atom obstruction")

# Echo and paired grade-six gates, as in the shifted-pair certificate.
T=z**3*(3*z*z-15*z+20)
E=exact_div(S.expand(16*J5(t*z)-T*J5(2*t)),t*z*(z-2),z)
A=2*y**3-3*y**2*z-9*y*y+15*y*z+10*y-20*z
B=2*y*z-5*y-3*z*z+11*z-10
G=exact_div(S.expand(y**3*A*(3*z*z-15*z+20)*J5(2*t)-16*z*B*J5(t*y)),t*y,y)
G1=exact_div(G,y-2,y)
check(S.expand(G1.subs(y,z)-(z**3-6*z**2+10*z)*E)==0,"echo-pair exact common guard")
G0=exact_div(G1-(z**3-6*z**2+10*z)*E,y-z,y)

# Strict A_M^2 source supports and actual right null's clean9 evaluation.
f=x*(x-t)*(x-2*t)*(x-t*z)
m0=S.integrate(g*J(J(f)),(x,0,1))
m1=S.integrate(g*J(J(x*f)),(x,0,1))
L=primitive(t*y*m0-m1)
I=S.Matrix(5,5,lambda i,j:S.Rational(S.factorial(i+1)*S.factorial(j+1),S.factorial(i+j+4))).inv()
ell=S.Matrix(1,5,[exact_div(t**(j-1)*(16*z**j-2**j*T),z*(z-2),z)
                      for j in range(1,6)])
r0=I*S.Matrix([1]+[j*(1-h)**(j-1) for j in range(2,6)])
r1=I*S.Matrix([1,0,0,0,0])
P=r1*(ell*r0)[0]-r0*(ell*r1)[0]
Phi=sum(P[j]*x**(j+1)for j in range(5))
K=primitive(Phi.subs(x,t*y)*J5(2*t)-Phi.subs(x,2*t)*J5(t*y))
K0=exact_div(K,t**3*y*(y-2),h,t,z,y)
check([S.Poly(a,h,t,z,y).degree_list()for a in [E,G0,K0]]==
      [(4,4,3,0),(4,4,5,3),(8,10,3,3)],"original polynomial degrees")
print("exact causal-pair and clean right-null gates; only earned clock factors removed")

C=F.fmpz_mpoly_ctx.get(["h","t","z","y"])
def zpoly(P):
    return C.from_dict({k:int(v)for k,v in S.Poly(P,h,t,z,y).terms()})
EE,GG,KK,LL=map(zpoly,[E,G0,K0,L])
W=[GG.resultant(LL,"y"),KK.resultant(LL,"y")]
check([a.degrees() for a in W]==[(10,16,8,0),(14,19,6,0)],"exact inner projection degrees")
P0=[EE.resultant(a,"z")for a in W]
check([a.degrees()for a in P0]==[(62,68,0,0),(66,66,0,0)],
      "characteristic-zero t-degree caps")
print("integer t-projections have exact formal degrees 68 and 66")

def xp(k, mod, prime):
    X=F.nmod_poly([0,1],prime)
    ans=F.nmod_poly([1],prime)
    base=X
    while k:
        if k%2:
            ans=ans*base%mod
        base=base*base%mod
        k//=2
    return ans
quart=F.nmod_poly([1,-18,84,-132,66],19)
X=F.nmod_poly([0,1],19)
check(quart.degree()==4 and (xp(19**2,quart,19)-X).gcd(quart).degree()==0
      and xp(19**4,quart,19)==X,"off-center host irreducible modulo 19")
check(S.expand(D(h)-(2*h-1)*(66*h**4-132*h**3+84*h*h-18*h+1))==0,"fixed host factorization")
p491=491
d491=F.nmod_poly(coef,p491)
for host in [45,246]:
    check(d491(host)==0 and d491.derivative()(host)!=0,"simple host place")
    polys=[]
    for Pj in P0:
        arr=[0]*(Pj.degrees()[1]+1)
        for (i,j,k,b),v in Pj.to_dict().items():
            check(k==b==0,"t-projection contains only host and t")
            arr[j]=(arr[j]+int(v)*pow(host,i,p491))%p491
        polys.append(F.nmod_poly(arr,p491))
    check([Pj.degree()for Pj in polys]==[68,66],"unit leaders in both fixed fields")
    check(polys[0].gcd(polys[1]).degree()==0,"nonzero characteristic-zero resultant")
    print(f"p491 host {host}: original degree-68 and degree-66 projections coprime")
print("rank-three initial-pair branch excluded")

# Remaining reverse pair: recover its terminal clean read without dividing
# by a realized causal moment, host derivative, or effective weight.
l=S.integrate(g*J(J(f)),(x,0,1))
n=S.integrate((1-x)*g*J(J(f)),(x,0,1))
scale=S.ilcm(S.Poly(l,h,t,z).clear_denoms()[0],S.Poly(n,h,t,z).clear_denoms()[0])
l=S.expand(scale*l)
n=S.expand(scale*n)
eta=ell*I
q=1-h
P=S.Poly(sum(coef[j]*sum(x**i*q**(j-1-i)for i in range(j))for j in range(1,6)),x)
Psi=S.Poly(sum(eta[j]*x**j for j in range(5)),x)
K=primitive(Psi.eval(q))
H=S.Poly(Psi.as_expr()-Psi.eval(q),x).exquo(S.Poly(x-q,x))
check(H.degree()==3 and P.degree()==4,"formal cubic and quartic")
CF=F.fmpq_mpoly_ctx.get(["h","t","z","y"])
def fq(P):
    return CF.from_dict({k:F.fmpq(int(v.p),int(v.q))for k,v in S.Poly(P,h,t,z,y).terms()})
def flint_primitive(P):
    import math
    ds=P.to_dict()
    den=math.lcm(*(int(v.q)for v in ds.values()))
    arr={k:int(v.p)*(den//int(v.q))for k,v in ds.items()}
    cnt=math.gcd(*arr.values())
    return C.from_dict({k:v//cnt for k,v in arr.items()})
def hom(p, l, n):
    d=p.degree()
    return sum(fq(p.nth(j))*l**(d-j)*n**j for j in range(d+1))
l0,n0,q0=map(fq,[l,n,q])
H0,Hq,Pc,Pq=map(fq,[H.nth(0),H.eval(q),P.nth(0),P.eval(q)])
Q=flint_primitive(hom(H,l0,n0)*((n0-q0*l0)*Pc*Hq-n0*Pq*H0)+q0*hom(P,l0,n0)*Hq*H0)
check(Q.degrees()==(18,20,10,0),"homogeneous reverse clean-pair gate")
R0=EE.resultant(zpoly(K),"z")
R1=EE.resultant(Q,"z")
check([v.degrees()for v in [R0,R1]]==[(24,15,0,0),(94,74,0,0)],"exact reverse t-projection degrees")
check([min(k[1]for k in v.to_dict())for v in [R0,R1]]==[3,6],"exact earned zero-scale factors")
def strip(P,b):
    return C.from_dict({(i,j-b,k,o):v for (i,j,k,o),v in P.to_dict().items()})
R0=strip(R0,3)
R1=strip(R1,6)
hosts=[45,232,246,260,447]
check(sorted(int(a)for a,k in d491.roots()if k==1)==hosts,"complete simple fixed-host split")
for host in hosts:
    pol=[]
    for Pc0 in [R0,R1]:
        arr=[0]*(Pc0.degrees()[1]+1)
        for (i,j,k,b),v in Pc0.to_dict().items():
            check(k==b==0,"reverse t-projection contains only host and t")
            arr[j]=(arr[j]+int(v)*pow(host,i,p491))%p491
        pol.append(F.nmod_poly(arr,p491))
    check([Pc0.degree()for Pc0 in pol]==[12,68],"unit reverse projected leaders")
    check(pol[0].gcd(pol[1]).degree()==0,"reverse projected gcd")
    print(f"p491 host {host}: reverse degree-12 and degree-68 projections coprime after earned scale removal")
print("complete rank-three complementary echo exclusion; unrestricted stage interval unchanged")
