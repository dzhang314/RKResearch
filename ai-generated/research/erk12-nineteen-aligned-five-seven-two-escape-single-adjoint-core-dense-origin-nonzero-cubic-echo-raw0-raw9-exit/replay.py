#!/usr/bin/env python3
import math, sympy as S, flint as F
t,z,y,v,x=S.symbols("t z y v x")
def J(a):return 132*a**5-330*a**4+300*a**3-120*a*a+20*a-1
def q(z):return 3*z*z-15*z+20
def T(z):return z**3*q(z)
def f(z):return z*z*(2-z)
def k(z):return z*z*(z-1)*(3*z-7)/3
def rat(a):return S.factor(S.cancel(a))
def div(a,b):return S.Poly(S.expand(a),t,z,y).exquo(S.Poly(b,t,z,y)).as_expr()
P=J(2*t);Sc=-3*P/4
E=div(16*J(t*z)-T(z)*P,z-2)
ma,mb,mc=J(t),-P/4,(T(z)*P/16-Sc*k(z))/f(z)
def card(ns,a,x):return S.prod(x-b for b in ns if b!=a)/S.prod(a-b for b in ns if b!=a)
m=sum(m0*card([1,2,z],a,y)for a,m0 in zip([1,2,z],[ma,mb,mc]))
L=rat(m.subs(y,0)+Sc*(15*z+7)/6)
K=lambda a:rat(3+(a-2)*(3*(z**3-3*z*z-3*z+12)/q(z)-3)/(z-2))
M1=(y*y-v)/2;M2=(y**3-v)/3;M3=(y**4+(y-2)*v)/4
M4=S.expand((3+z)*M3-(2+3*z)*M2+2*z*M1)
M5=S.expand((3+z)*M4-(2+3*z)*M3+2*z*M2)
W=S.expand(y**5+(y*y+y-3)*v-5*M4)
p0=rat(M5.subs({y:0,v:1})+K(0)*(15*z+7)/18)
pz=rat((M5.subs({y:z,v:f(z)})-z**6/6+K(z)*k(z)/3)/f(z))
PC=rat(sum(a*card([0,1,2,z],b,y)for a,b in zip([p0,-S.Rational(1,6),S.Rational(5,3),pz],[0,1,2,z])))
B=(1-y)*(2-y)*(z-y)/(2*z)
R=-y*((z-4)*y*y+6*y-2*z)/(z-2)
N1=rat(L*(J(t*y)-Sc*W.subs(v,R)-R*m)+B*(Sc*W.diff(v)+m))
N2=rat(L*(Sc*(M5.subs(v,R)-y**6/6-PC*R)+K(y)*(J(t*y)-R*m)/3)+B*(Sc*(PC-M5.diff(v))+K(y)*m/3))
D1=div(S.fraction(N1)[0],y*(y-1)*(y-2))
D2=div(S.fraction(N2)[0],y*(y-1)*(y-2))
C=F.fmpz_mpoly_ctx.get(["t","z","y"]);t0,z0,y0=C.gens()
def pm(a):
 P=S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
 return C.from_dict({ks:int(v)for ks,v in P.terms()})
for i,A0 in enumerate([D1,D2]):
    vv=A0.subs(y,z)
    assert S.Poly(vv,t,z).rem(S.Poly(E,t,z)).is_zero
D1=div(D1-D1.subs(y,z),y-z);D2=div(D2-D2.subs(y,z),y-z)
EE,AA,BB=map(pm,[E,D1,D2])
RR=AA.resultant(BB,"y")
assert (AA.degrees(),BB.degrees(),RR.degrees())==((10,6,1),(10,9,2),(30,20,0))
def sat(A,b):
 while True:
  a,r=divmod(A,b)
  if r:return A
  A=a
QQ=RR
for guard in [z0,z0-1,z0-2,pm(P),pm(S.fraction(L)[0])]:
 QQ=sat(QQ,guard)
for ll,m0 in S.factor_list(S.fraction(L)[0])[1]:
 QQ=sat(QQ,pm(ll))
assert QQ.degrees()==(20,16,0)
PP=EE.resultant(QQ,"z")
def pu(a):
    d=a.to_dict()
    return F.fmpz_poly([d.get((j,0,0),0)for j in range(a.degrees()[0]+1)])
ou=pu(PP)

def check_den(A):
    # Every raw equation denominator is a product of known clock and J guards.
    d=pm(S.fraction(A)[1])
    for b in [z0,z0-1,z0-2,pm(P),pm(q(z))]:
        d=sat(d,b)
    assert d.degrees()==(0,0,0)
for A in [N1,N2,L]:
    check_den(A)
assert ou.degree()==125 and sorted((a.degree(),m)for a,m in ou.factor()[1])==[(1,1),(1,4),(4,4),(5,2),(5,4),(74,1)]
assert ou.gcd(pu(pm(P))).degree()==5
E1,at1=divmod(EE,z0-1)
assert pu(at1).degree()==5 and pu(at1).gcd(ou).degree()==5
assert pu(E1.resultant(QQ,"z")).gcd(pu(at1)).degree()==0
Cz=C.from_dict({(a,0,c):v for(a,b,c),v in EE.to_dict().items()if b==4})
Cq=F.fmpq_mpoly_ctx.get(["t","z","y"])
def remc(A):
 M=Cq.from_dict(A.to_dict())%Cq.from_dict(Cz.to_dict());den=F.fmpz(1)
 for v in M.to_dict().values():den=den.lcm(v.denom())
 return C.from_dict({k:(v*den).numer()for k,v in M.to_dict().items()})
e1,q1=map(remc,[EE,QQ])
assert pu(Cz).degree()==5 and pu(Cz).gcd(ou).degree()==5
assert pu(Cz).gcd(pu(remc(e1.resultant(q1,"z")))).degree()==0
print("exact raw9 marker and fifth-moment gates, earned origin-denominator and infinity reductions, degree-74 field remains")
def md(A,var,rs,p):
 d={}
 for ks,v in A.to_dict().items():
    j=ks[var]
    d[j]=(d.get(j,0)+int(v)*math.prod(pow(w,ks[k],p)for k,w in rs.items()))%p
 return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])
p=47;t0=15;z0v=29;y0v=12
PM=F.fmpz_mod_poly_ctx(p)
F74=[a for a,m in ou.factor()[1] if a.degree()==74][0]
sp=PM([int(v)%p for v in F74])
assert sp.degree()==74 and not sp(t0) and sp.derivative()(t0)
a,b=md(EE,1,{0:t0},p),md(QQ,1,{0:t0},p)
assert a.degree()==4 and b.degree()==16 and a.gcd(b)==PM([-z0v,1])
a,b=md(AA,2,{0:t0,1:z0v},p),md(BB,2,{0:t0,1:z0v},p)
assert a.degree()==1 and b.degree()==2 and a.gcd(b)==PM([-y0v,1])
def next10(p,t,z,y):
    c=F.fmpz_mod_poly_ctx(p)
    X=c([0,1]);O=c([1]); Z=c([])
    def inv(a):return pow(int(a)%p,-1,p)
    def e(a,b):return int(a(b)) if isinstance(a,type(X)) else a%p
    def J(x):return 132*(t*x)**5-330*(t*x)**4+300*(t*x)**3-120*(t*x)**2+20*t*x-1
    q=(3*z*z-15*z+20)%p;f=z*z*(2-z)%p; k=z*z*(z-1)*(3*z-7)*inv(3)%p
    S0=-3*J(2)*inv(4)%p
    w5=-4*inv(3)%p;w6=k;w7=-z**3*q*inv(12)%p;w9=J(y)*inv(S0)%p
    def card(ns,a):
        r=O
        for b in ns:
            if a!=b:r*=(X-b)*inv(a-b)
        return r
    def rc(a,ns,M):
        cc=card(ns,a)
        return sum(int(cc[i])*m for i,m in enumerate(M))
    def taps(x,v,w,ns):
        M=[(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),(x**5+(x*x+x-3)*v-w)*inv(5)][:len(ns)]
        return [rc(a,ns,M)*inv(a)for a in ns]
    MP=sum(card([1,2,z],a)*m for a,m in zip([1,2,z],[J(1),-J(2)*inv(4),(J(z)-S0*k)*inv(f)]))
    c_w=(15*z+7)*inv(6)%p
    V0=-inv(e(MP,0)+S0*c_w)%p
    w8=V0*c_w%p
    R=X*X*(2-X)-4*(X-1)*(X-z)*inv(2-z)
    lam=(V0-e(R,0))*inv(-2*z)%p
    R+=lam*(X-1)*(X-2)*(X-z)
    WR=(J(X)-R*MP)*inv(S0)
    assert e(WR,0)==w8
    T6=[v%p for v in taps(z,f,w6,[1,2])]
    T7=[v%p for v in taps(z,0,w7,[1,2,z])]
    T8=[v%p for v in taps(0,V0,w8,[1,2,z])]
    s7z=T7[2]*f%p
    s72=(w7-(z-1)*s7z)%p
    s71=(-s72-s7z)%p
    kz=(s71+4*s72+z*z*s7z)*inv(w7)%p
    K=3+(kz-3)*(X-2)*inv(z-2)
    L=-(3*z-8)*(X-2)*inv(q)
    def cal(x,vs,ww,a,s2,sz):
        ps=(sum(b**5*v for b,v in zip([1,2,z],a))-x**6*inv(6)+e(K,x)*ww*inv(3))*inv(vs)%p
        qs=(a[0]+4*s2+z*z*sz-e(K,x)*ww)*inv(vs)%p
        p0=(a[1]+s2*inv(4))*w5
        if len(a)==3:p0+=sz*inv(f)*w6+(a[2]-sz*inv(f))*w7
        hs=(p0-e(L,x)*ww)*inv(vs)%p
        return ps,qs,hs
    s62=((1-z)*f-T6[0])%p
    s8z=(w8-V0+T8[0])*inv(z-2)%p
    s82=(V0-T8[0]-s8z)%p
    cal6=cal(z,f,w6,T6,s62,0)
    cal8=cal(0,V0,w8,T8,s82,s8z)
    pp,qq,hh=[sum(card([1,2,z,0],a)*b for a,b in zip([1,2,z,0],d))for d in zip([-inv(6),0,0],[5*inv(3),-1,0],cal6,cal8)]
    out=[]
    v9=e(R,y);w9=e(WR,y)
    ns=[1,2,z,y]
    for status,v,w,guards in [("clean",Z,J(X)*inv(S0),[2,z]),("raw",R,WR,[0,1,2,z,y])]:
        U=taps(X,v,w,ns)
        PG=sum(a**5*u for a,u in zip(ns,U))-X**6*inv(6)-pp*v+K*w*inv(3)
        M=[(1-X)*v,w+(1-X)*v,qq*v+K*w]
        VS=[rc(a,[0,2,z],[b-U[0]-y**j*U[3]*v9 for j,b in enumerate(M)])for a in [0,2,z]]
        LHS=VS[0]*inv(V0)*w8+(U[1]+VS[1]*inv(4))*w5+VS[2]*inv(f)*w6+(U[2]-VS[2]*inv(f))*w7+U[3]*w9
        PH=LHS-hh*v-L*w
        if status=="raw" and (e(PG,y) or e(PH,y)):
            return ("old raw9 residual contradiction",e(PG,y),e(PH,y))
        guard=O
        for a in guards:guard*=X-a
        a,b=divmod(PG,guard);d,e0=divmod(PH,guard)
        if b or e0:return "bad old divisor",status,b,e0
        out.append((status,a.degree(),d.degree(),a.gcd(d).degree(),str(a),str(d)))
    return lam,V0,out

data=next10(p,t0,z0v,y0v)
assert data[0:2]==(21,17)
assert [(a,b,c,d)for a,b,c,d,_,_ in data[2]]==[("clean",4,4,0),("raw",1,1,0)]
print("degree-74 good place modulo 47 fixes t,z,y=15,29,12; clean quartics and raw linears are both coprime")
