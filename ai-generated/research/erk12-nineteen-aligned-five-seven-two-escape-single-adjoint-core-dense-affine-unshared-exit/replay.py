#!/usr/bin/env python3
import math
import flint as F
Q=F.fmpq_mpoly_ctx.get(["t","z","y","x"]); Z=F.fmpz_mpoly_ctx.get(["t","z","y","x"])
t,z,y,x=Q.gens()
def c(a):return Q.constant(a)
def ex(a,b):
 v,r=divmod(a,b)
 if r: raise ArithmeticError((a.degrees(),b.degrees(),len(r.to_dict())))
 return v
def D(a):return a*(132*(t*a)**5-330*(t*a)**4+300*(t*a)**3-120*(t*a)**2+20*t*a-1)
q=3*z*z-15*z+20
T=z**3*q
p=z*z*q*D(c(2))
U=ex(16*D(z)-T*D(c(2)),z*(z-2))
def B(a):return p+U*(a-2)
assert B(z)*z==16*D(z)
a0=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
b0=2*y*z-5*y-3*z*z+11*z-10
G=ex(y**3*a0*B(y)-16*z**3*b0*D(y),y*(y-2)*(y-z))
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
f=z*z*(2-z)
k0=z*z*(z-1)*(3*z-7)
def r(a):return -a*((z-4)*a*a+6*a-2*z)
w8=y*(y-2)*(y-1)*(12*y*y-21*y*z-21*y+15*z*z+7*z)
L=24*z*z*q*(z-2)*f*r(y)
M1=L*D(c(1))
M2=-ex(L,c(4))*D(c(2))
M3=ex(L,f)*D(z)+ex(L,4*z*z*q*f)*B(z)*k0
M4=ex(L*(z-2),r(y))*D(y)+ex(L,8*z*z*q*r(y))*B(y)*w8
nodes=[c(1),c(2),z,y]
De=(z-1)*(y-1)*(z-2)*(y-2)*(y-z)
mm=c(0)
for j,(n,m) in enumerate(zip(nodes,[M1,M2,M3,M4])):
    v,w=c(1),c(1)
    for i,n2 in enumerate(nodes):
        if i!=j:v*=n-n2;w*=x-n2
    mm+=m*ex(De,v)*w
PP=ex((z-2)*De*L*D(x)-r(x)*mm,x*(x-1)*(x-2))
dp=PP.to_dict()
H=c(0)
for j in range(4):
    cc=Q.from_dict({(a,b,d,0):g for (a,b,d,k),g in dp.items() if k==j})
    H+=cc*(2*U-p)**j*U**(3-j)

assert 2*w8 == 15*(y-z)*(y-2)*(r(y)-(z-2)*y*y*(2-y))-(3*y*y+3*y-14)*r(y)-(z-2)*y**3*(3*y*y-15*y+20)
assert (U.degrees(),G.degrees(),H.degrees())==((5,4,0,0),(5,4,4,0),(20,26,6,0))
H=ex(H,z*z*(z-1)*(z-2)**3*y*(y-1)*(y-2)*(y-z)*B(y))
assert H.degrees()==(15,15,1,0)

def sub(P,zz,yy):
    vals=[F.fmpq(0)]*(P.degrees()[0]+1)
    for (a,b,d,k),g in P.to_dict().items():
        assert k==0
        vals[a]+=g*zz**b*yy**d
    return F.fmpq_poly(vals)

def scalar_taps(nodes,values):
    x0=F.fmpq_poly([0,1])
    ans=[]
    for a in nodes:
        P=F.fmpq_poly([1])
        for b in nodes:
            if a!=b:P*= (x0-b)/(a-b)
        ans.append(sum(P[j]*v for j,v in enumerate(values))/a)
    return ans

# Verify the fallback ordinate at the only permitted case where B_* vanishes.
z3=F.fmpq(3);y4=F.fmpq(4)
q3=F.fmpq(2);f3=F.fmpq(-9);w7=-z3**3*q3/12
t7=scalar_taps([F.fmpq(1),F.fmpq(2),z3],[z3**2/2,z3**3/3,z3**4/4])
s7z=t7[2]*f3
s72=w7-(z3-1)*s7z
s71=-s72-s7z
k3=(s71+4*s72+z3**2*s7z)/w7
k4=3+(k3-3)*(y4-2)/(z3-2)
for W in [F.fmpq(0),F.fmpq(1)]:
    t9=scalar_taps([F.fmpq(1),F.fmpq(2),z3,y4],[y4**2/2,y4**3/3,y4**4/4,(y4**5-W)/5])
    raw=sub(r(y),z3,y4)[0]/(z3-2)
    fallback=scalar_taps([F.fmpq(1),F.fmpq(2),z3],[-t9[3]*raw,W-y4*t9[3]*raw,k4*W-y4**2*t9[3]*raw])[0]-t9[0]
    assert fallback==2*W/5+F.fmpq(16,15)
for zz,yy,target in [(F.fmpq(3),F.fmpq(18,7),0),(F.fmpq(3),F.fmpq(4),1),(F.fmpq(5,3),F.fmpq(110,57),0)]:
    assert not sub(A,zz,yy)
    aaa,bbb,qq=[sub(v,zz,yy)[0] for v in [a0,b0,q]]
    ww=-yy**3*aaa*qq/(12*zz*bbb) if bbb else F.fmpq(-8,3)
    gate=3*sub(B(y),zz,yy)*ww+4*zz**2*qq*sub(D(y),zz,yy)
    hh=gate.gcd(sub(H,zz,yy))
    assert gate.degree()==5 and hh.degree()==target
    if target:
        assert hh(F.fmpq(1,6))==0 and sub(D(z),zz,yy)(F.fmpq(1,6))==0
for zz,roots in [(F.fmpq(3),[F.fmpq(18,7),F.fmpq(4)]),(F.fmpq(5,3),[F.fmpq(0),F.fmpq(110,57)])]:
    fv=[F.fmpq(0)]*3
    for (a,b,d,k),v in A.to_dict().items():
        assert a==k==0; fv[d]+=v*zz**b
    ff=F.fmpq_poly(fv)
    assert ff.degree()==2 and all(not ff(j) for j in roots)
assert 46*46-4*9*60<0
print("exact affine raw marker gate (15,15,1); all exceptional z=3,5/3 fibres excluded")

def mp(P):
    d=F.fmpz(1)
    for v in P.to_dict().values():d=d.lcm(v.denom())
    vals={k:(v*d).numer() for k,v in P.to_dict().items()}
    g=F.fmpz(0)
    for v in vals.values():g=g.gcd(v)
    return Z.from_dict({k:v//g for k,v in vals.items()})

qU,qB0,qB2,qBz,qBy,qRy=map(mp,[U,B(c(0)),B(c(2)),B(z),B(y),r(y)])
A,G,H,J=map(mp,[A,G,H,B(c(1))])
tt,zz,_,xx=Z.gens()
AG=A.resultant(G,"y")
AH=A.resultant(H,"y")
G1=ex(AG,zz**3*(zz-2)*(zz-3)*(3*zz-5)*(9*zz*zz-46*zz+60))
H1=ex(AH,zz*(zz-2)*(2*tt*zz-1)**2*(66*tt**4*zz**4-132*tt**3*zz**3+84*tt*tt*zz*zz-18*tt*zz+1)**2)
assert (G1.degrees(),H1.degrees(),J.degrees())==((10,11,0,0),(20,20,0,0),(5,4,0,0))
full=A.resultant(G+xx*H,"y")
mixed=Z.from_dict({(a,b,c,0):v for (a,b,c,d),v in full.to_dict().items() if d==1})
assert mixed.degrees()==(20,30,0,0)
def zp(m):
    d=m.to_dict()
    assert all((a,c,d0)==(0,0,0) for a,b,c,d0 in d)
    return F.fmpz_poly([d.get((0,j,0,0),0) for j in range(m.degrees()[1]+1)])
P,Qj,M=map(zp,[G1.resultant(H1,"t"),G1.resultant(J,"t"),G1.resultant(mixed,"t")])
assert (P.degree(),Qj.degree(),M.degree())==(420,95,505)
z0=F.fmpz_poly([0,1])
gJ=P.gcd(Qj)
assert gJ.degree()==20 and gJ==gJ[20]*z0**20
gM=P.gcd(M)
assert sorted((f.degree(),n) for f,n in gM.factor()[1])==[(1,90),(165,1)]
critical=[f for f,n in gM.factor()[1] if f.degree()==165][0]
assert not(gM % z0**90)
print("exact projections 420,95,505; eta=t excluded, same-y residual irreducible degree 165")

p=43;z=17;t=29;y=26
def poly_on(S,a,others):
    vals={}
    for ks,v in S.to_dict().items():
        h=int(v)%p
        for k,w in others.items():h=h*pow(w,ks[k],p)%p
        j=ks[a];vals[j]=(vals.get(j,0)+h)%p
    return F.fmpz_mod_poly_ctx(p)([vals.get(j,0) for j in range(max(vals)+1)])
def norm_eval(S,vs):
    return sum((int(v)%p)*math.prod(pow(w,j,p) for w,j in zip(vs,k)) for k,v in S.to_dict().items())%p
ctx=F.fmpz_mod_poly_ctx(p)
sp=ctx([int(v)%p for v in critical])
assert sp.degree()==165 and not sp(z) and sp.derivative()(z)
aa,bb=[poly_on(PP,0,{1:z}) for PP in [G1,H1]]
assert aa.degree()==10 and bb.degree()==20 and aa.gcd(bb)==ctx([-t,1])
ay,by=[poly_on(PP,2,{0:t,1:z}) for PP in [A,H]]
assert ay.degree()==2 and by.degree()==1 and ay.gcd(by)==ctx([-y,1])
assert all(norm_eval(V,[t,z,y,0]) for V in [qU,qB0,qB2,qBz,qBy,qRy,J])
print("simple good place modulo 43: z=17, t=29, y=26; formal elimination degrees retained")
fctx=F.fmpz_mod_poly_ctx(p)
X=fctx([0,1]);O=fctx([1]);Z=fctx([])
def inv(a):return pow(int(a)%p,-1,p)
def ev(P,x):return int(P(x)) if isinstance(P,type(X)) else P%p
def D(x):return x*(132*(t*x)**5-330*(t*x)**4+300*(t*x)**3-120*(t*x)**2+20*t*x-1)
q=(3*z*z-15*z+20)%p
f=z*z*(2-z)%p
k=z*z*(z-1)*(3*z-7)*inv(3)%p
u=(16*D(z)-z**3*q*D(2))*inv(z*(z-2))%p
p2=z*z*q*D(2)%p
B=p2+u*(X-2)
R=-X*((z-4)*X*X+6*X-2*z)*inv(z-2)
assert len({0,1,2,z,y})==5 and all(a%p for a in [t,u,q,f,ev(B,0),ev(B,1),ev(B,2),ev(B,z),ev(B,y),ev(R,y)])
w5=-4*inv(3)%p; w6=k; w7=-z**3*q*inv(12)%p
w8=y*(y-2)*(y-1)*(12*y*y-21*y*z-21*y+15*z*z+7*z)*inv(6*(z-2))%p
w9=-4*z*z*q*D(y)*inv(3*ev(B,y))%p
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
assert a98==8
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
    M.append((D(j)+3*ev(B,j)*wj*inv(4*z*z*q))*inv(ev(R,j))%p)
MP=sum(card(ns,a)*b for a,b in zip(ns,M))
WR,rem=divmod(-4*z*z*q*(D(X)-R*MP)*inv(3),B)
assert not rem
out=[]
for st,v,w,l,guards in [("clean",Z,-4*z*z*q*D(X)*inv(3),B,[0,2,z,y]),("raw",R,WR,O,[0,1,2,z,y])]:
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
    assert gp.degree()==gq.degree()==(7 if st=="clean" else 6)
    assert gcd.degree()==0
    out.append((st,G.degree(),H.degree()))
assert out==[("clean",3,3),("raw",1,1)]
print("actual stage 10: full-degree clean cubics and raw linears are coprime after exact donor deflation")
