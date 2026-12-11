#!/usr/bin/env python3
import sympy as S
import flint as F
h,t,z,y,x=S.symbols("h t z y x")
D=[-1,20,-120,300,-330,132]
def J(X):
    return X*sum(D[j]*sum(X**i*h**(j-1-i) for i in range(j)) for j in range(1,6))
q=3*z*z-15*z+20
T=z**3*q
f=z*z*(2-z)
k=z*z*(z-1)*(3*z-7)/3
R=-y*((z-4)*y*y+6*y-2*z)/(z-2)
W=y*(y-1)*(y-2)*(12*y*y-21*y*z-21*y+15*z*z+7*z)/(6*(z-2))
def rat(a):return S.factor(S.cancel(a))
def symdiv(a,b):
    return S.Poly(S.expand(a),t,z,y,h).exquo(S.Poly(b,t,z,y,h)).as_expr()
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
U=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
V=2*y*z-5*y-3*z*z+11*z-10
E=symdiv(16*J(t*z)-T*J(2*t),t*z*(z-2))
GN=y**3*U*q*J(2*t)-16*z*V*J(t*y)
Gplain=symdiv(GN,t*y*(y-2))
G=symdiv(Gplain-(z**3-6*z*z+10*z)*E,y-z)
def hnum(scale,zvalue,guard):
    m1,m2,m3=J(t),-J(2*t)/4,(zvalue-scale*k)/f
    m=m1*(y-2)*(y-z)/(z-1)+m2*(y-1)*(y-z)/(2-z)+m3*(y-1)*(y-2)/((z-1)*(z-2))
    res=rat(J(t*y)-R*m-scale*W)
    return symdiv(S.fraction(res)[0],guard)
H=hnum(-3*J(2*t)/4,T*J(2*t)/16,t*y*(y-1)*(y-2))
he=hnum(-3*J(2*t)/4,J(t*z),t*y*(y-1)*(y-2)*(y-z))
hp=hnum(-12*J(t*z)/T,J(t*z),t*y*(y-1)*(y-2)*(y-z))
gp=symdiv(y**3*U*J(t*z)-z**4*V*J(t*y),t*y*(y-z))
Jd=S.diff(J(x),x).subs(x,2*t)
p=491
PM=F.fmpz_mod_poly_ctx(p)
roots=set((int(a),m)for a,m in PM(D).roots())
assert PM(D).degree()==5 and roots=={(45,1),(232,1),(246,1),(260,1),(447,1)}
def construct(P,ns,names):
    pol=S.Poly(P,*ns).clear_denoms()[1].primitive()[1]
    return F.fmpz_mpoly_ctx.get(names).from_dict({ks:int(v) for ks,v in pol.terms()})
def ex(A,B):
    a,b=divmod(A,B)
    assert not b
    return a
def project(M,variable,host):
    vals={}
    for ks,v in M.to_dict().items():
        assert all(j in (variable,3) or k==0 for j,k in enumerate(ks))
        k=ks[variable]
        vals[k]=(vals.get(k,0)+int(v)*pow(host,ks[3],p))%p
    return PM([vals.get(k,0) for k in range(max(vals)+1)])
C=F.fmpz_mpoly_ctx.get(["t","z","y","h"])
Tm,Zm,Ym,Hm=C.gens()
AA,EE,GG,HH,JD=[construct(P,[t,z,y,h],["t","z","y","h"])for P in [A,E,G,H,Jd]]
BG=ex(AA.resultant(GG,"y"),Zm**2)
BH=ex(AA.resultant(HH,"y"),Zm-2)
assert [a.degrees() for a in [EE,BG,BH]]==[(4,3,0,4),(8,14,0,8),(8,10,0,8)]
E2,crit=divmod(EE,Zm-2)
assert crit==4*JD
P1=ex(EE.resultant(BG,"z"),JD)
P2=ex(EE.resultant(BH,"z"),JD)
PD=E2.resultant(BG,"z")
Cz=C.from_dict({(a,0,b,c):u for (a,j,b,c),u in EE.to_dict().items() if j==3})
assert Cz.degrees()==(4,0,0,4) and [(k,int(v))for k,v in Cz.to_dict().items() if k[0]==4]==[((4,0,0,0),-2640)]
CQ=F.fmpq_mpoly_ctx.get(["t","z","y","h"])
def qq(A):return CQ.from_dict(A.to_dict())
def zqi(A):
    ds=F.fmpz(1)
    for v in A.to_dict().values():ds=ds.lcm(v.denom())
    assert int(ds)%p
    return C.from_dict({k:(v*ds).numer() for k,v in A.to_dict().items()})
def remc(A):return zqi(qq(A)%qq(Cz))
def divc(A):
    Q,R=divmod(qq(A),qq(Cz))
    assert not R
    return zqi(Q)
P1,P2=map(divc,[P1,P2])
EI,BI,HI=map(remc,[EE,BG,BH])
assert (EI.degrees(),BI.degrees(),HI.degrees())==((3,2,0,4),(3,12,0,8),(3,9,0,8))
RI=remc(EI.resultant(BI,"z"))
RJ=remc(EI.resultant(HI,"z"))
degrees=(68,48,72,4,4,3,3)
assert tuple(a.degrees()[0] for a in [P1,P2,PD,JD,Cz,RI,RJ])==degrees
for hh,_ in sorted(roots):
    a,b,d,e,u,v,w=[project(mm,0,hh) for mm in [P1,P2,PD,JD,Cz,RI,RJ]]
    assert tuple(a0.degree() for a0 in [a,b,d,e,u,v,w])==degrees
    assert a.gcd(b).degree()==0 and d.gcd(e).degree()==0 and u.gcd(v).degree()==u.gcd(w).degree()==0
print("off all three early clean labels: exact critical and infinity deflations, five full-degree places")

def hom(P,var,expr,d):
    return S.cancel(d**S.Poly(P,var).degree()*P.subs(var,expr))
for label,expr,g0,h0,power,expect in [
    ("p",h/2,gp,hp,1,(20,11)),("r",h/z,Gplain,he,3,(22,13))]:
    p0,p1,p2=[construct(hom(a,t,expr,1 if label=="p" else z),[t,z,y,h],["t","z","y","h"])for a in [A,g0,h0]]
    X1=ex(p0.resultant(p1,"y"),Zm**power)
    X2=ex(p0.resultant(p2,"y"),Zm**power)
    assert tuple(a.degrees()[1] for a in [X1,X2])==expect
    for hh,_ in sorted(roots):
        a,b=[project(P,1,hh)for P in [X1,X2]]
        assert (a.degree(),b.degree())==expect and a.gcd(b).degree()==0
    print("early shared "+label+": five full-degree coprime projections, degrees "+str(expect[0])+" and "+str(expect[1]))
p0,p1,p2=[construct(hom(a,y,h/t,t),[t,z,y,h],["t","z","y","h"])for a in [A,E,he]]
X1=p0.resultant(p1,"z")
X2=p0.resultant(p2,"z")
assert (X1.degrees()[0],X2.degrees()[0])==(16,18)
for hh,_ in sorted(roots):
    a,b=[project(P,0,hh)for P in [X1,X2]]
    assert (a.degree(),b.degree())==(16,18) and a.gcd(b).degree()==0
print("early shared y: five full-degree coprime projections, degrees 16 and 18")
