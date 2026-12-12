#!/usr/bin/env python3
import math
import flint as F
import sympy as S
t,z,y,x=S.symbols("t z y x")
def J(X):return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
q=3*z*z-15*z+20
U=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
V=2*y*z-5*y-3*z*z+11*z-10
def symdiv(a,b):
    return S.Poly(S.expand(a),t,z,y).exquo(S.Poly(b,t,z,y)).as_expr()
E=symdiv(16*J(t*z)-z**3*q*J(2*t),z-2)
G1=symdiv(y**3*U*q*J(2*t)-16*z*V*J(t*y),y-2)
G=symdiv(G1-(z**3-6*z*z+10*z)*E,y-z)
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
cz=F.fmpz_mpoly_ctx.get(["t","z","y"])
t0,z0,y0=cz.gens()
def zz(a):
    pp=S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
    return cz.from_dict({ks:int(v) for ks,v in pp.terms()})
def ex(A,b):
    q,r=divmod(A,b)
    assert not r
    return q
def u(A):
    dd=A.to_dict()
    assert all(not (b or c) for a,b,c in dd)
    return F.fmpz_poly([dd.get((j,0,0),0) for j in range(A.degrees()[0]+1)])
A,E,G,JD=map(zz,[A,E,G,S.diff(J(x),x).subs(x,2*t)])
BG=ex(A.resultant(G,"y"),z0**2)
PG=E.resultant(BG,"z")
assert E.degrees()==(5,4,0) and BG.degrees()==(10,18,0) and PG.degrees()==(120,0,0)
C=cz.from_dict({(a,0,b):v for (a,k,b),v in E.to_dict().items() if k==4})
E2,e2=divmod(E,z0-2)
assert e2==320*t0*JD and u(E2.resultant(BG,"z")).gcd(u(JD)).degree()==0
CQ=F.fmpq_mpoly_ctx.get(["t","z","y"])
def rem(A):
    P=CQ.from_dict(A.to_dict())%CQ.from_dict(C.to_dict())
    n=F.fmpz(1)
    for v in P.to_dict().values():n=n.lcm(v.denom())
    return cz.from_dict({k:(v*n).numer()for k,v in P.to_dict().items()})
assert u(rem(rem(E).resultant(rem(BG),"z"))).gcd(u(C)).degree()==0
factors=u(PG).factor()[1]
assert sorted((a.degree(),k)for a,k in factors)==[(1,3),(4,1),(5,1),(5,1),(5,5),(10,1),(68,1)]
assert u(PG).gcd(u(C)).degree()==5 and u(PG).gcd(u(JD)).degree()==4
f5a,f5b=[a for a,k in factors if a.degree()==5 and k==1]
assert (f5a[0],f5b[0])==(19,23)
f10=[a for a,k in factors if a.degree()==10][0]
f68=[a for a,k in factors if a.degree()==68][0]
def sympoly(A):
    return S.Poly(sum(int(v)*t**j for j,v in enumerate(A)),t)
assert sympoly(f10).count_roots(-S.oo,S.oo)==0

def md(A,var,residues,p):
    d={}
    for ks,v in A.to_dict().items():
        j=ks[var]
        d[j]=(d.get(j,0)+int(v)*math.prod(pow(w,ks[k],p) for k,w in residues.items()))%p
    return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])
def ug(A):
    return F.fmpz_poly([int(c) for c in reversed(S.Poly(A,t).clear_denoms()[1].all_coeffs())])
def zsub(A,zv):
    return sum(int(v)*t**a*zv**b for(a,b,c),v in A.to_dict().items() if not c)
def certify(f,p,tv,zv,yv):
    R=F.fmpz_mod_poly_ctx(p)
    fp=R([int(c)%p for c in f])
    assert fp.degree()==f.degree() and not fp(tv) and fp.derivative()(tv)
    e,b=md(E,1,{0:tv},p),md(BG,1,{0:tv},p)
    assert e.degree()==4 and b.degree()==18 and e.gcd(b)==R([-zv,1])
    a,g=md(A,2,{0:tv,1:zv},p),md(G,2,{0:tv,1:zv},p)
    assert a.degree()==2 and g.degree()==4 and a.gcd(g)==R([-yv,1])
certify(f5a,17,6,3,4)
certify(f5b,17,15,13,0)
for ff,zv in [(f5a,S.Integer(3)),(f5b,S.Rational(5,3))]:
    assert not ug(zsub(E,zv))%ff and not ug(zsub(BG,zv))%ff
def aconst(zz,yy):
    return sum(int(v)*zz**b*yy**c for(a,b,c),v in A.to_dict().items() if not a)
assert all(not aconst(zv,yv) for zv,yv in [(S.Integer(3),4),(S.Integer(3),S.Rational(18,7)),(S.Rational(5,3),0),(S.Rational(5,3),S.Rational(110,57))])
assert (18*pow(7,-1,17))%17!=4 and (110*pow(57,-1,17))%17!=0
assert ug(J(4*t)-2*J(2*t)).gcd(f5a).degree()==0
print("exact finite t projection; critical, infinity, both exceptional quintic fields and the nonreal degree-ten field excluded")
certify(f68,13,7,7,11)
print("simple degree-68 place modulo 13 fixes t=7, z=7, y=11 with unit-leading equations")
p=13; t=7; z=7; y=11
fctx=F.fmpz_mod_poly_ctx(p)
X=fctx([0,1]);O=fctx([1]);Z=fctx([])
def inv(a):return pow(int(a)%p,-1,p)
def ev(P,x):return int(P(x)) if isinstance(P,type(X)) else P%p
def D(x):return 132*(t*x)**5-330*(t*x)**4+300*(t*x)**3-120*(t*x)**2+20*t*x-1
q=(3*z*z-15*z+20)%p
f=z*z*(2-z)%p
k=z*z*(z-1)*(3*z-7)*inv(3)%p
R=-X*((z-4)*X*X+6*X-2*z)*inv(z-2)
w5=-4*inv(3)%p; w6=k; w7=-z**3*q*inv(12)%p
w8=y*(y-2)*(y-1)*(12*y*y-21*y*z-21*y+15*z*z+7*z)*inv(6*(z-2))%p
assert D(2)%p
w9=-4*D(y)*inv(3*D(2))%p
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
V8=ev(R,y)
T6=modvec(taps(z,f,w6,[1,2]))
T7=modvec(taps(z,0,w7,[1,2,z]))
T8=modvec(taps(y,V8,w8,[1,2,z]))
T9=modvec(taps(y,0,w9,[1,2,z,y]))
a98=T9[3]
assert a98==11
s7z=T7[2]*f%p
s72=(w7-(z-1)*s7z)%p
s71=(-s72-s7z)%p
kz=(s71+4*s72+z*z*s7z)*inv(w7)%p
K=3+(kz-3)*(X-2)*inv(z-2)
def stop_cal(c,vs,ww,S0,s2,sz):
    P=(sum(a**5*b for a,b in zip([1,2,z],S0))-c**6*inv(6)+ev(K,c)*ww*inv(3))*inv(vs)%p
    Q=(S0[0]+4*s2+z*z*sz-ev(K,c)*ww)*inv(vs)%p
    return P,Q
qs6=(1-z)*f-T6[0]
qs8z=(w8-(1-y)*V8+T8[0])*inv(z-2)%p
qs82=((1-y)*V8-T8[0]-qs8z)%p
p6,q6=stop_cal(z,f,w6,T6,qs6,0)
p8,q8=stop_cal(y,V8,w8,T8,qs82,qs8z)
ns=[1,2,z,y]
PP=sum(card(ns,a)*b for a,b in zip(ns,[-inv(6),5*inv(3),p6,p8]))
QQ=sum(card(ns,a)*b for a,b in zip(ns,[0,-1,q6,q8]))
M=[]
for j, wj in zip(ns,[0,0,w6,w8]):
    M.append((D(j)+3*D(2)*wj*inv(4))*j*inv(ev(R,j))%p)
MP=sum(card(ns,a)*b for a,b in zip(ns,M))
Rlin,rem=divmod(R,X)
assert not rem
WR=-4*(D(X)-Rlin*MP)*inv(3*D(2))
out=[]
for st,v,w,l,guards in [("clean",Z,-4*D(X)*inv(3*D(2)),O,[2,z,y]),("raw",R,WR,O,[1,2,z,y])]:
    V=v*l
    U=taps(X,V,w,ns,l)
    gp=sum(a**5*b for a,b in zip(ns,U))-X**6*l*inv(6)-PP*V+K*w*inv(3)
    vy=V8*U[-1]*(1-(X-y)*inv(a98))
    marks=[(1-X)*V,w+(1-X)*V,QQ*V+K*w]
    gq=rc(1,[1,2,z],[a-y**j*vy for j,a in enumerate(marks)])-U[0]
    hs=O
    for a in guards:hs*=X-a
    G,rg=divmod(gp,hs)
    H,rh=divmod(gq,hs)
    assert not rg and not rh
    gcd=G.gcd(H)
    assert gp.degree()==gq.degree()==6 and gcd.degree()==0
    out.append((st,G.degree(),H.degree()))
assert out==[("clean",3,3),("raw",2,2)]
assert (-3*(3+z+y)+5*ev(K,0))%p==7
print("stage 10: deflated clean cubics and raw quadratics coprime; clean origin coefficient is nonzero")
