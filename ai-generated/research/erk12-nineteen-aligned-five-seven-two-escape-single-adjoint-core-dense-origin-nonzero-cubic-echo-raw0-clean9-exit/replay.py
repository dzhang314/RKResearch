#!/usr/bin/env python3
import sympy as S, flint as F
t,z,y,x,w=S.symbols("t z y x w")
def J(X):return 132*X**5-330*X**4+300*X**3-120*X*X+20*X-1
q=lambda z:3*z*z-15*z+20
T=lambda z:z**3*q(z)
f=lambda z:z*z*(2-z)
k=lambda z:z*z*(z-1)*(3*z-7)/3
def rat(a):return S.factor(S.cancel(a))
def card(ns,a):return S.Poly(S.prod(x-b for b in ns if b!=a)/S.prod(a-b for b in ns if b!=a),x)
def spec(a,ns,M):
    return sum(v*card(ns,a).nth(j)for j,v in enumerate(M))
P=J(2*t);Y=J(t*y);Sc=-3*P/4
U=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
V=2*y*z-5*y-3*z*z+11*z-10
def div(A,B):return S.Poly(S.expand(A),t,z,y).exquo(S.Poly(B,t,z,y)).as_expr()
E=div(16*J(t*z)-T(z)*P,z-2)
G1=div(y**3*U*q(z)*P-16*z*V*Y,y-2)
G=div(G1-(z**3-6*z*z+10*z)*E,y-z)

ns=[1,2,z]
def normal(v):
 return [rat(spec(a,ns,[y*y/2-v/2,y**3/3-v/3,(y**4+(y-2)*v)/4])/a) for a in ns]
K=rat(3+(y-2)/(z-2)*(3*(z**3-3*z*z-3*z+12)/q(z)-3))
u=normal(0)
W=rat(y**5-5*sum(a**4*b for a,b in zip(ns,u)))
Fifth=rat(sum(a**5*b for a,b in zip(ns,u))-y**6/6+K*W/3)

P0=S.factor(S.cancel(Fifth*12*q(z)/(y*y*(y-2)*(y-z))))
F0=div(y**2*(12*y**3-15*y*y*z-45*y*y+60*y*z+40*y-60*z)*P+16*Y,y-2)
vz=S.Poly(F0,y).eval(z)
c0=rat(vz/E)
assert c0==1
H0=div(F0-c0*E,y-z)
CC=F.fmpz_mpoly_ctx.get(["t","z","y"]);tc,zc,yc=CC.gens()
def mp(a):
    s=S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
    return CC.from_dict({k:int(v)for k,v in s.terms()})
AA,EE,HH=map(mp,[P0,E,H0])
Fz=AA.resultant(HH,"y")
assert Fz.degrees()==(10,12,0)
def sat(A,b):
 while True:
  q0,r=divmod(A,b)
  if r:return A
  A=q0
Fz=sat(sat(Fz,zc),zc-2)
R=EE.resultant(Fz,"z");d=R.to_dict()
U=F.fmpz_poly([d.get((j,0,0),0)for j in range(R.degrees()[0]+1)])
assert U.degree()==90 and sorted((a.degree(),m)for a,m in U.factor()[1])==[(1,2),(5,4),(68,1)]


fac68=[a for a,m in U.factor()[1] if a.degree()==68][0]
assert (AA.degrees(),HH.degrees())==((0,3,2),(5,3,3))
def pu(A):
 d=A.to_dict()
 return F.fmpz_poly([d.get((j,0,0),0)for j in range(A.degrees()[0]+1)])
Cz=CC.from_dict({(a,0,c):v for (a,b,c),v in EE.to_dict().items() if b==4})
CQ=F.fmpq_mpoly_ctx.get(["t","z","y"])
def remc(A):
 B=CQ.from_dict(A.to_dict())%CQ.from_dict(Cz.to_dict())
 d=F.fmpz(1)
 for v in B.to_dict().values():d=d.lcm(v.denom())
 return CC.from_dict({k:(v*d).numer()for k,v in B.to_dict().items()})
re,rf=map(remc,[EE,Fz])
assert (re.degrees(),rf.degrees())==((4,3,0),(4,11,0)) and U.gcd(pu(Cz)).degree()==5
assert pu(remc(re.resultant(rf,"z"))).gcd(pu(Cz)).degree()==0
def md(P,var,rests,p):
 d={}
 for ks,v in P.to_dict().items():
   j=ks[var]
   d[j]=(d.get(j,0)+int(v)*__import__('math').prod(pow(w,ks[k],p)for k,w in rests.items()))%p
 return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])

# Exact clean5/7 coefficient of the pure A0W advance.
u7=[rat(spec(a,[1,2,z],[z*z/2,z**3/3,z**4/4])/a)for a in [1,2,z]]
v6=f(z); w6=k(z); w7=-T(z)/12; w5=-S.Rational(4,3)
s72=w7-(z-1)*u7[2]*v6
assert rat((u7[1]+s72/4)*w5+u7[2]*w6+(z-2)*(3*z-8)*w7/q(z))==0
p=37; t0=25; z0=17; y0=6
PM=F.fmpz_mod_poly_ctx(p); P68=PM([int(a)%p for a in fac68])
assert P68.degree()==68 and not P68(t0) and P68.derivative()(t0)
a,b=md(EE,1,{0:t0},p),md(Fz,1,{0:t0},p)
assert a.degree()==4 and b.degree()==12 and a.gcd(b)==PM([-z0,1])
a,b=md(AA,2,{0:t0,1:z0},p),md(HH,2,{0:t0,1:z0},p)
assert a.degree()==2 and b.degree()==3 and a.gcd(b)==PM([-y0,1])
print("exact degree-90 projection and infinity deflation; remaining degree-68 place fixes t,z,y=25,17,6 modulo 37")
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
    ns=[1,2,z,y]
    for status,v,w,guards in [("clean",Z,J(X)*inv(S0),[2,z,y]),("raw",R,WR,[0,1,2,z])]:
        U=taps(X,v,w,ns)
        PG=sum(a**5*u for a,u in zip(ns,U))-X**6*inv(6)-pp*v+K*w*inv(3)
        M=[(1-X)*v,w+(1-X)*v,qq*v+K*w]
        VS=[rc(a,[0,2,z],[b-U[0]for b in M])for a in [0,2,z]]
        LHS=VS[0]*inv(V0)*w8+(U[1]+VS[1]*inv(4))*w5+VS[2]*inv(f)*w6+(U[2]-VS[2]*inv(f))*w7+U[3]*w9
        PH=LHS-hh*v-L*w
        guard=O
        for a in guards:guard*=X-a
        a,b=divmod(PG,guard);d,e0=divmod(PH,guard)
        if b or e0:return "bad old divisor",status,b,e0
        out.append((status,a.degree(),d.degree(),a.gcd(d).degree(),str(a),str(d)))
    return lam,V0,out

res=next10(p,t0,z0,y0)
assert res[0:2]==(15,15)
assert [(i,j,k,m) for i,j,k,m,_,_ in res[2]]==[("clean",3,3,0),("raw",2,2,0)]
print("actual stage 10 fifth scalar and pure fifth-head advances are full-degree and coprime in both statuses")
