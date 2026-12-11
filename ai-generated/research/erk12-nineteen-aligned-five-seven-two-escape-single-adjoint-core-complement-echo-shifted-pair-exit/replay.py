#!/usr/bin/env python3
import math
import flint as F
import sympy as S

def check(ok, label):
    if not ok:
        raise SystemExit("FAIL: " + label)

x,h,t,z,y,W=S.symbols("x h t z y W")
D=[-1,20,-120,300,-330,132]
Dh=sum(v*h**j for j,v in enumerate(D))
def J5(X):
    return X*sum(D[j]*sum(X**i*h**(j-1-i) for i in range(j)) for j in range(1,6))
def rat(v):
    return S.factor(S.cancel(v))
def same(u,v,label):
    check(rat(u-v)==0,label)

# Actual grade-six clean calibration. A tap times its clock is the
# corresponding quadrature weight for the first four monomial advances.
def pooled(nodes, recipient, fourth):
    target=[recipient**2/2,recipient**3/3,recipient**4/4,
            (recipient**5-fourth)/5][:len(nodes)]
    result=[]
    for node in nodes:
        card=S.Poly(S.prod(x-other for other in nodes if other!=node),x)
        den=node*S.prod(node-other for other in nodes if other!=node)
        result.append(rat(sum(card.nth(j)*v for j,v in enumerate(target))/den))
    return result
q=3*z*z-15*z+20
third7=-z**3*q/12
w5=-S.Rational(4,3)
taps7=pooled([1,2,z],z,third7)
slots7=[1,2,z]
cal2=rat((S.Rational(4,3)+32*S.Rational(1,3)-S.Rational(2)**6/6)/w5)
calz=rat((sum(node**5*v for node,v in zip(slots7,taps7))-z**6/6)/third7)
aff=rat(cal2+(calz-cal2)*(y-2)/(z-2))
same(cal2,-1,"clean stage-five calibration")
same(calz,-(z**3-3*z**2-3*z+12)/q,"clean echo calibration")
slots9=[1,2,z,y]
taps9=pooled(slots9,y,W)
resid=rat(sum(node**5*v for node,v in zip(slots9,taps9))-y**6/6-aff*W)
A=2*y**3-3*y**2*z-9*y*y+15*y*z+10*y-20*z
B=2*y*z-5*y-3*z*z+11*z-10
same(resid,y**3*A/60+W*z*B/(5*q),"clean pair fifth-monomial residual")

T=z**3*q
E=S.Poly(S.expand(16*J5(t*z)-T*J5(2*t)),z).exquo(S.Poly(t*z*(z-2),z)).as_expr().expand()
G=S.Poly(S.expand(y**3*A*q*J5(2*t)-16*z*B*J5(t*y)),y).exquo(S.Poly(t*y,y))
G1=G.exquo(S.Poly(y-2,y))
same(G1.eval(z), (z**3-6*z**2+10*z)*E,"echo-exact second pair guard")
G0=S.Poly(G1.as_expr()-(z**3-6*z**2+10*z)*E,y).exquo(S.Poly(y-z,y)).as_expr().expand()
check(S.Poly(G0,h,t,z,y).degree_list()==(4,4,5,3),"pair cubic degree")
print("exact localized grade-six clean moment gate: cubic after both earned clock divisions")

# Reverse seed's moment measure has no more than two nonvanishing atoms;
# one lies at the first pair. Use three unscaled Hankel minors.
seed=(1-x)**2*(x-h)**2
P3=x*(x-2*t)*(x-t*z)
mom=[S.integrate(seed*P3*x**j,(x,0,1)) for j in range(5)]
def prim(P):
    return S.Poly(P,h,t,z,y).clear_denoms()[1].primitive()[1].as_expr()
H=prim(S.det(S.Matrix(3,3,lambda i,j:mom[i+j])))
m=[mom[j+1]-t*y*mom[j] for j in range(4)]
U=prim(m[0]*m[2]-m[1]**2)
V=prim(m[1]*m[3]-m[2]**2)
check([S.Poly(a,h,t,z,y).degree_list() for a in [E,H,U,V]]==
      [(4,4,3,0),(6,6,3,0),(4,6,2,2),(4,6,2,2)],"exact gate degrees")

# Exact characteristic-zero projection and quotient modulo the fixed host.
# First variable t makes division by the guard's constant t-leader exact.
CZ=F.fmpz_mpoly_ctx.get(["t","h","z","y"])
CQ=F.fmpq_mpoly_ctx.get(["t","h","z","y"])
def zz(poly):
    return CZ.from_dict({(b,a,c,d):int(v) for (a,b,c,d),v in S.Poly(poly,h,t,z,y).terms()})
def qq(poly):
    return CQ.from_dict(poly.to_dict())
Fixed=qq(zz(Dh))
Ch=qq(zz(S.cancel(J5(2*t)/(2*t))))
R=zz(E).resultant(zz(H),"z")
check(R.degrees()==(24,30,0,0),"exact integer resultant degree")
Q0,R0=divmod(qq(R)%Fixed,Ch**3)
check(not R0%Fixed,"exact guard cube division modulo D5")
Q0=Q0%Fixed
check(Q0.degrees()==(12,4,0,0),"exact quotient degree")
pr=491
check(all(int(v.q)%pr for v in Q0.to_dict().values()),"integral-local quotient coefficients")
print("exact integer t-degree 24 projection; exact guard cube quotient t-degree 12 in the fixed host algebra")

# Reduced computations use only the actual integral roots forced successively
# by unit leading coefficients; they do not reduce arbitrary tableau data.
CM=F.nmod_mpoly_ctx.get(["t","z","y"],pr)
def mm(poly,host):
    out={}
    for (a,*k),v in S.Poly(poly,h,t,z,y).terms():
        k=tuple(k)
        out[k]=(out.get(k,0)+int(v)*pow(host,a,pr))%pr
    return CM.from_dict(out)
def univ(poly):
    if not poly:
        return F.nmod_poly([],pr)
    check(poly.degrees()[1:]==(0,0),"univariate projection")
    return F.nmod_poly([poly.to_dict().get((i,0,0),0) for i in range(poly.degrees()[0]+1)],pr)
def lead(poly,j):
    deg=poly.degrees()[j]
    return CM.from_dict({tuple(0 if i==j else n for i,n in enumerate(k)):v
                         for k,v in poly.to_dict().items() if k[j]==deg})
Dmod=F.nmod_poly(D,pr)
hosts=[45,232,246,260,447]
check(Dmod.degree()==5 and sorted(int(a) for a,k in Dmod.roots() if k==1)==hosts,
      "five complete simple split host residues")
for host in hosts:
    poly=F.nmod_poly([sum((int(v.p)*pow(int(v.q),-1,pr)*pow(host,k[1],pr))
                         for k,v in Q0.to_dict().items() if k[0]==i)%pr for i in range(13)],pr)
    ee, gg, uu, vv=map(lambda p:mm(p,host),[E,G0,U,V])
    check(poly.degree()==12,"unit projected t-leader")
    check(ee.degrees()[1]==3 and poly.gcd(univ(lead(ee,1))).degree()==0,
          "z has unit cubic leader at every projected t-root")
    check(uu.degrees()[2]==2 and poly.gcd(univ(ee.resultant(lead(uu,2),"z"))).degree()==0,
          "y has unit quadratic leader at every remaining t,z root")
    a=univ(ee.resultant(gg.resultant(uu,"y"),"z"))
    b=univ(ee.resultant(gg.resultant(vv,"y"),"z"))
    check(a.degree()==b.degree()==118,"observed residue projection degrees")
    check(poly.gcd(a).gcd(b).degree()==0,"final residue coprimality")
    print(f"p491 host {host}: degree-12 t and unit z/y lifts; combined residue gcd 1")
print("verified real shifted second-pair exclusion; no stage-bound change")
