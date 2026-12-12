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
# The actual normalized clean9 tap to the only earlier y-donor, raw8.
ns=[1,2,z,y]
Ms=[y*y/2,y**3/3,y**4/4,(y**5-w)/5]
Uy=rat(spec(y,ns,Ms)/y)
U1=rat(spec(1,ns,Ms))
Kz=3*(z**3-3*z*z-3*z+12)/q(z)
Ky=rat(3+(y-2)*(Kz-3)/(z-2))
Yr=rat((spec(1,[1,2,z],[0,w,Ky*w])-U1)/card([1,2,z],1).eval(y))
# Yr is the actual product R(y)*Uy, recovered before dividing by a tap.
ma,mb,mc=J(t),-P/4,(T(z)*P/16-Sc*k(z))/f(z)
m=rat(ma*(y-2)*(y-z)/(z-1)+mb*(y-1)*(y-z)/(2-z)+mc*(y-1)*(y-2)/((z-1)*(z-2)))
coeff=(15*(y-z)*(y-2)-(3*y*y+3*y-14))/12
offs=-(15*(y-z)*(y-2)*f(y)+T(y))/12
H=rat((Uy*(Y-Sc*offs)-Yr*(m+Sc*coeff)).subs(w,Y/Sc))
Hn,Hd=S.fraction(H)
Hz=div(Hn,y-2)
C=F.fmpz_mpoly_ctx.get(["t","z","y"]);T0,Z0,Y0=C.gens()
def pz(a):
    pp=S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
    return C.from_dict({k:int(v)for k,v in pp.terms()})
EE,GG,HH=map(pz,[E,G,Hz])
P1=GG.resultant(HH,"y")

PP=EE.resultant(P1,"z")
d=PP.to_dict()
P=F.fmpz_poly([d.get((j,0,0),0)for j in range(PP.degrees()[0]+1)])

assert S.expand(Hd-960*y*(y-z)*(z-1)*q(z)*J(2*t))==0
assert [m.degrees() for m in [EE,GG,HH,P1]]==[(5,4,0),(5,6,4),(10,5,7),(75,54,0)]
assert P.degree()==452
ff=P.factor()[1]
assert sorted((a.degree(),m)for a,m in ff)==[(1,8),(1,12),(2,4),(4,12),(5,4),(5,26),(8,4),(28,2),(138,1)]
def ponly(A):
    d=A.to_dict()
    assert all(not (b or c) for a,b,c in d)
    return F.fmpz_poly([d.get((j,0,0),0)for j in range(A.degrees()[0]+1)])
zp=F.fmpz_poly([0,1])
jp=ponly(pz(J(2*t)))
assert P.gcd(jp).degree()==5 and not P%zp**8
for field,m in ff:
    if field.degree() in [2,8]:
        py=S.Poly(sum(int(c)*t**j for j,c in enumerate(field)),t)
        assert py.count_roots(-S.oo,S.oo)==0
E1,at1=divmod(EE,Z0-1)
a1=ponly(at1)
assert a1.degree()==5 and P.gcd(a1).degree()==5
assert a1.gcd(ponly(E1.resultant(P1,"z"))).degree()==0
Cinf=C.from_dict({(a,0,c):v for (a,b,c),v in EE.to_dict().items() if b==4})
CQ=F.fmpq_mpoly_ctx.get(["t","z","y"])
def remc(A):
    B=CQ.from_dict(A.to_dict())%CQ.from_dict(Cinf.to_dict())
    den=F.fmpz(1)
    for v in B.to_dict().values():den=den.lcm(v.denom())
    return C.from_dict({k:(v*den).numer()for k,v in B.to_dict().items()})
ev,pv=map(remc,[EE,P1])
ci=ponly(Cinf)
assert ci.degree()==5 and P.gcd(ci).degree()==5
assert ev.degrees()==(4,3,0) and pv.degrees()==(4,43,0)
assert ci.gcd(ponly(remc(ev.resultant(pv,"z")))).degree()==0
F28=[a for a,m in ff if a.degree()==28][0]
F138=[a for a,m in ff if a.degree()==138][0]
print("exact degree-452 projection; special, nonreal and forbidden factors excluded")
Q=F.fmpq_poly(list(F28));qq0=F.fmpq_poly([])
def red(a):return a%Q
def inv(a):
    g,s,t=a.xgcd(Q)
    assert g.degree()==0
    return red(s/g[0])
def trim(L):
    while L and not L[-1]:L.pop()
    return L
def evalp(A,x):
    r=qq0
    for a in reversed(A): r=red(r*x+a)
    return r
def rem(a,b):
    a=a[:]
    d=inv(b[-1])
    while len(a)>=len(b):
        k=len(a)-len(b);c=red(a[-1]*d)
        for j,u in enumerate(b):a[j+k]=red(a[j+k]-c*u)
        trim(a)
    return a
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    if not a:return a
    r=inv(a[-1]);return [red(u*r)for u in a]
def czpol(P):
    ret=[qq0]*(P.degrees()[1]+1)
    for (a,b,c),v in P.to_dict().items():
        assert not c
        ret[b]=red(ret[b]+F.fmpq_poly([0]*a+[v]))
    return trim(ret)

def diag(P):
 d={}
 for (a,b,c),v in P.to_dict().items():
    k=(a,b+c,0);d[k]=d.get(k,0)+v
 return C.from_dict(d)
GZ=gcd(czpol(EE),czpol(diag(GG)))
assert len(GZ)==2
assert not evalp(czpol(diag(HH)),-GZ[0])
def md(A,var,rs,p):
 d={}
 for ks,v in A.to_dict().items():
    j=ks[var]
    d[j]=(d.get(j,0)+int(v)*__import__('math').prod(pow(w,ks[k],p)for k,w in rs.items()))%p
 return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])

def field_place(field,pp,tv,zv,yv):
    ctx=F.fmpz_mod_poly_ctx(pp)
    pol=ctx([int(v)%pp for v in field])
    assert pol.degree()==field.degree() and not pol(tv) and pol.derivative()(tv)
    e,b=md(EE,1,{0:tv},pp),md(P1,1,{0:tv},pp)
    assert e.degree()==4 and b.degree()==54 and e.gcd(b)==ctx([-zv,1])
    a,b=md(GG,2,{0:tv,1:zv},pp),md(HH,2,{0:tv,1:zv},pp)
    assert a.degree()==4 and b.degree()==7 and a.gcd(b)==ctx([-yv,1])
field_place(F28,19,13,17,17)
print("degree-28 field has exact y=z, by a diagonal common root and simple good place")
field_place(F138,41,16,12,33)
def stage10(p,t,z,y,verbose=False):
    ctx=F.fmpz_mod_poly_ctx(p)
    X=ctx([0,1]);O=ctx([1]);Z=ctx([])
    def inv(a):return pow(int(a)%p,-1,p)
    def ev(P,x):return int(P(x)) if isinstance(P,type(X)) else P%p
    def Jd(x):return 132*(t*x)**5-330*(t*x)**4+300*(t*x)**3-120*(t*x)**2+20*t*x-1
    q=(3*z*z-15*z+20)%p
    f=z*z*(2-z)%p
    k=z*z*(z-1)*(3*z-7)*inv(3)%p
    JP=Jd(2)%p
    S0=-3*JP*inv(4)%p
    w5=-4*inv(3)%p;w6=k;w7=-z**3*q*inv(12)%p
    w9=Jd(y)*inv(S0)%p
    def card(ns,a):
        ret=O
        for b in ns:
            if a!=b:ret*= (X-b)*inv(a-b)
        return ret
    def rc(a,ns,ms):
        cc=card(ns,a)
        return sum(int(cc[i])*ms[i] for i in range(len(ms)))
    def taps(a,v,w,ns,l=O):
        ms=[(a**2*l-v)*inv(2),(a**3*l-v)*inv(3),(a**4*l+(a-2)*v)*inv(4),(a**5*l+(a*a+a-3)*v-w)*inv(5)][:len(ns)]
        return [rc(x0,ns,ms)*inv(x0) for x0 in ns]
    def modvec(V):return [ev(a,0) for a in V]
    ns=[1,2,z,y]
    T6=modvec(taps(z,f,w6,[1,2]))
    T7=modvec(taps(z,0,w7,[1,2,z]))
    T9=modvec(taps(y,0,w9,ns))
    a98=T9[3]
    s7z=T7[2]*f%p
    s72=(w7-(z-1)*s7z)%p
    s71=(-s72-s7z)%p
    kz=(s71+4*s72+z*z*s7z)*inv(w7)%p
    K=3+(kz-3)*(X-2)*inv(z-2)
    L=card([1,2,z],1)
    Vy=(rc(1,[1,2,z],[0,w9,ev(K,y)*w9])-T9[0])*inv(ev(L,y)*a98)%p
    Ry=X*X*(2-X)-4*(X-1)*(X-z)*inv(2-z)
    lam=(Vy-ev(Ry,y))*inv((y-1)*(y-2)*(y-z))%p
    R=Ry+lam*(X-1)*(X-2)*(X-z)
    w8=(15*(y-z)*(y-2)*(Vy-y*y*(2-y))-(3*y*y+3*y-14)*Vy-y**3*(3*y*y-15*y+20))*inv(12)%p
    M0=[Jd(1)%p,-JP*inv(4)%p,(Jd(z)-S0*w6)*inv(f)%p]
    MP=sum(M0[j]*card([1,2,z],a)for j,a in enumerate([1,2,z]))
    WR=(Jd(X)-R*MP)*inv(S0)
    if ev(WR,y)!=w8:
        return ("bad old marker",lam,a98)
    T8=modvec(taps(y,Vy,w8,[1,2,z]))
    def stop_cal(c,vs,ww,S0,s2,sz):
        P=(sum(a**5*b for a,b in zip([1,2,z],S0))-c**6*inv(6)+ev(K,c)*ww*inv(3))*inv(vs)%p
        Q=(S0[0]+4*s2+z*z*sz-ev(K,c)*ww)*inv(vs)%p
        return P,Q
    qs6=(1-z)*f-T6[0]
    qs8z=(w8-(1-y)*Vy+T8[0])*inv(z-2)%p
    qs82=((1-y)*Vy-T8[0]-qs8z)%p
    p6,q6=stop_cal(z,f,w6,T6,qs6,0)
    p8,q8=stop_cal(y,Vy,w8,T8,qs82,qs8z)
    PP=sum(card(ns,a)*b for a,b in zip(ns,[-inv(6),5*inv(3),p6,p8]))
    QQ=sum(card(ns,a)*b for a,b in zip(ns,[0,-1,q6,q8]))
    out=[]
    for st,v,w,guards in [("clean",Z,Jd(X)*inv(S0),[2,z,y]),("raw",R,WR,[1,2,z,y])]:
        U=taps(X,v,w,ns)
        gp=sum(a**5*b for a,b in zip(ns,U))-X**6*inv(6)-PP*v+K*w*inv(3)
        vy=Vy*U[-1]*(1-(X-y)*inv(a98))
        marks=[(1-X)*v,w+(1-X)*v,QQ*v+K*w]
        gq=rc(1,[1,2,z],[a-y**j*vy for j,a in enumerate(marks)])-U[0]
        hs=O
        for a in guards:hs*=X-a
        G,rg=divmod(gp,hs)
        H,rh=divmod(gq,hs)
        if rg or rh:
            return ("bad donor",st,rg,rh)
        gcd=G.gcd(H)
        out.append((st,gp.degree(),gq.degree(),gcd.degree(),str(G),str(H)))
    return (lam,a98,out)

out=stage10(41,16,12,33)
assert out[0:2]==(16,15)
assert all(row[1:4]==(6,6,0)for row in out[2])
print("degree-138 place modulo 41 gives t,z,y=16,12,33; both actual stage-10 residual pairs are full-degree and coprime")
