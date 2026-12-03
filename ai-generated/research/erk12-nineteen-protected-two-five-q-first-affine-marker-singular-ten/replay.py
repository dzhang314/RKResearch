#!/usr/bin/env python3
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
import flint
from functools import reduce
from math import gcd
K,z=field('z',s.QQ)
RX,X=ring('x',K.to_domain())
N=lambda c,d=1:K(c)/d
zero=K.zero;one=K.one
P=3*z*z-15*z+20
L=-2*(3*z*z-9*z+4)
Q=L*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
def red(f):return RX(f).rem(Q)
def dcoef(v,j):
  return [N(-1),N(20),N(-120),N(300),N(-330),N(132)][j]*red(v**j if j else RX.one)
def powp(v,e):
 o=RX.one
 for _ in range(e):o=red(o*v)
 return o
def S5(v):return -(v*(z-2)**2+z*z-7*z+12)/P
r=-5*S5(X)-3-z
def D(v):return (r+5*S5(v)+3+z)/5
assert D(X)==RX.zero
def Kv(v):return red(red(v*(v-2))*(v-z))
def Br(v):return red(powp(v,5)/5-(3+z)*powp(v,4)/4+(2+3*z)*powp(v,3)/3-z*powp(v,2))
def B1(v):return red(powp(v,6)/6-(3+z)*powp(v,5)/5+(2+3*z)*powp(v,4)/4-2*z*powp(v,3)/3)
BrR=Br(r); BrX=Br(X)
JE_R=B1(r)-red(r*BrR)
Bstar=B1(r)+red((5*S5(r)+3+z)*BrR)
Dr=D(r); Kr2=powp(Kv(r),2); Kx2=powp(Kv(X),2)
V0=red(r+red(r*(r-1))*(2*z+1-3*r))
Jd=red(Dr*(-red(Bstar*Kr2)+red(red((X-r)*(r-2))*(r-z))*red(2*red(Bstar*V0)+5*red(red(r*(r-1))*red(Kr2*Dr)))))
Mn=red(powp(Bstar,2)*Kx2)
c0=z*z*P*(z-2)
def marked(v,j):
  return red(c0*dcoef(RX(2),j)+(v-2)*(8*dcoef(RX(z),j)-z*z*P*dcoef(RX(2),j)))
A=[];B=[]
for j in range(6):
 a=red(c0*red(red(r*Dr)*dcoef(r,j))-N(3,2)*red(JE_R*marked(r,j)))
 b=red(red(Jd*red(c0*red(X*dcoef(X,j))+N(15,2)*red(BrX*marked(X,j))))+N(3,2)*red(Mn*marked(X,j)))
 A.append(a);B.append(b)
assert all(p.degree(X)<=1 for p in A+B)
print('both paid marker quintics reduced modulo actual Q2, with affine x coefficients',flush=True)
zz,xx,tt=s.symbols('z x t')
def norm(Ps):
 e=s.Add(*(el.as_expr().subs({s.Symbol('z'):zz,s.Symbol('x'):xx})*tt**i for i,el in enumerate(Ps)))
 nn,dd=s.fraction(s.cancel(e))
 assert not dd.has(xx,tt)
 for g,_ in s.factor_list(dd)[1]:
    assert s.rem(P.as_expr()*L.as_expr(),g,zz)==0
 num=s.Poly(nn,zz,xx,tt).primitive()[1].as_expr()
 f=s.factor_list(num)[1]
 def dim(p):return tuple(s.degree(p,v) for v in (zz,xx,tt))
 big=next((g for g,m in f if s.degree(g,tt)==5 and m==1),None)
 assert big is not None and dim(big) in ((31,1,5),(73,1,5))
 known=zz**2*(zz-2)**4 if dim(big)==(31,1,5) else zz**3*(zz-2)**9
 const=s.cancel(num/(known*big))
 assert const.is_Rational and const!=0
 return num
a,b=norm(A),norm(B)
ctx=flint.fmpz_mpoly_ctx.get(('z','x','t'),'lex')
def pol(f):return ctx.from_dict({m:int(c) for m,c in s.Poly(f,zz,xx,tt).terms()})
R=pol(a).resultant(pol(b),"t")
assert R.degrees()==(610,10,0)
c,ffs=R.factor()
assert len(ffs)==4

U=next(g for g,m in ffs if g.degrees()==(500,10,0) and m==1)
assert R==c*U*pol((3*zz*zz-9*zz+4)**5*zz**35*(zz-2)**65)
Qfl=pol(Q.as_expr())
Nf=Qfl.resultant(U,'x')
assert Nf.degrees()==(980,0,0)
gc,gs=Nf.factor()
g7=next(g for g,m in gs if g.degrees()[0]==7 and m==15)
g8=next(g for g,m in gs if g.degrees()[0]==8 and m==15)
G230=next(g for g,m in gs if g.degrees()[0]==230 and m==1)
g4=27*zz**4-261*zz**3+956*zz*zz-1580*zz+1000
lead=3*zz*zz-9*zz+4
exact_small=(zz-2)**5*(3*zz*zz-15*zz+20)**10*(zz-3)**20*(9*zz*zz-46*zz+60)**20*g4**25*(3*zz-5)**50*zz**60*lead**115
assert Nf==gc*G230*g7**15*g8**15*pol(exact_small)
print('exact padded degrees 610/10 and 980, with all guard factors and degree-230 norm',flush=True)
def sp_z(F):
    m=F.degrees()[0]; c=[0]*(m+1)
    for (i,j,k),a0 in F.to_dict().items():
        assert not j and not k
        c[i]=int(a0)
    return s.Poly.from_list(list(reversed(c)),zz,domain=s.QQ)
def poly_at_z(F,D,Z,*args):
    ID=1 if args and args[0]=='x' else 2
    de=F.degrees()[ID]
    rs=[D.zero]*(de+1)
    for (i,j,k),a0 in F.to_dict().items():
        if ID==1: assert not k
        if ID==2: assert not j
        rs[(i,j,k)[ID]]+=D(int(a0))*Z**int(i)
    return s.Poly.from_list(list(reversed(rs)),xx if ID==1 else tt,domain=D)

for f0 in [3*zz*zz-15*zz+20,9*zz*zz-46*zz+60,g4,sp_z(g8).as_expr()]:
    assert s.Poly(f0,zz).count_roots(-s.oo,s.oo)==0
for gg,key in [(sp_z(g7),'seven'),(s.Poly(lead,zz),'leader'),(s.Poly(zz-3,zz),'three'),(s.Poly(3*zz-5,zz),'five-thirds')]:
    assert gg.is_irreducible
    if gg.degree()==1:
        Z0=s.solve(gg.as_expr(),zz)[0]; D0=s.QQ
    else:
        Z0=s.CRootOf(gg.as_expr(),0); D0=s.QQ.algebraic_field(Z0)
    Z=D0.from_sympy(Z0)
    zero,one=D0.zero,D0.one
    def cv(v,d=1):return D0(v)/d
    ap=poly_at_z(Qfl,D0,Z,'x')
    k=ap if key=='leader' else s.gcd(ap,poly_at_z(U,D0,Z,'x'))
    assert k.degree()==1
    ggco=k.rep.to_list()
    xa=-ggco[1]/ggco[0]
    P0=3*Z*Z-15*Z+20
    assert P0 and Z and Z!=2
    Ss=lambda X:-(X*(Z-2)**2+Z*Z-7*Z+12)/P0
    rr=-5*Ss(xa)-3-Z
    if key=='seven':
        assert rr==Z; continue
    if key=='three':
        assert xa==rr==4; continue
    if key=='five-thirds':
        assert xa==rr==0; continue
    assert xa==(36+12*Z)/29
    assert rr and rr not in (one,2*one,Z) and xa and xa not in (2*one,Z,rr)
    DD=lambda X:(rr+5*Ss(X)+3+Z)/5
    kk=lambda X:X*(X-2)*(X-Z)
    br=lambda X:X**5/5-(3+Z)*X**4/4+(2+3*Z)*X**3/3-Z*X**2
    b1=lambda X:X**6/6-(3+Z)*X**5/5+(2+3*Z)*X**4/4-2*Z*X**3/3
    assert DD(rr) and not DD(xa)
    mr=-(b1(rr)+(5*Ss(rr)+3+Z)*br(rr))/DD(rr)
    assert mr
    C=kk(rr)**2/(2*mr)
    V=rr+rr*(rr-1)*(2*Z+1-3*rr-5*C)
    assert V
    tau=V*(rr-2)*(rr-Z)/mr
    xden=2*(C-(xa-rr)*tau)
    assert xden
    Wx=kk(xa)**2/xden+5*br(xa)
    Wr=mr+5*br(rr)
    cf=lambda v,j:cv([-1,20,-120,300,-330,132][j])*v**j
    ll=lambda v,j:cf(cv(2),j)+(v-2)*(8*cf(Z,j)/(Z*Z*P0)-cf(cv(2),j))/(Z-2)
    p1=s.Poly.from_list(list(reversed([rr*cf(rr,j)+cv(3,2)*Wr*ll(rr,j) for j in range(6)])),tt,domain=D0)
    p2=s.Poly.from_list(list(reversed([xa*cf(xa,j)+cv(3,2)*Wx*ll(xa,j) for j in range(6)])),tt,domain=D0)
    assert s.gcd(p1,p2).degree()==0
print('every small norm and actual leading-zero fibre exhausted in characteristic zero',flush=True)
G=G230
Tco=[0]*231
for (i,j,k),a0 in G.to_dict().items():
    assert not j and not k
    Tco[int(i)]=int(a0)
Qterms=pol(Q.as_expr()).to_dict()
Uterms=U.to_dict()
def D5(y):
    return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
def run(prime):
    gp=flint.nmod_poly(Tco,prime)
    assert gp.degree()==230,('z lead',gp.degree())
    _,factors=gp.factor()
    assert all(m==1 for _,m in factors),('z squarefree',)
    out=[]
    for g,_ in factors:
        KF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var="z",fq_type="FQ_NMOD",check_modulus=False)
        CC=flint.fq_default_poly_ctx(KF)
        Z=KF.gen()
        X=CC([KF.zero(),KF.one()])
        cv=lambda v:KF(int(v)%prime)
        zz=[KF.one()]
        for _ in range(U.degrees()[0]):
            zz.append(zz[-1]*Z)
        def proj(T,de):
            ret=[KF.zero()]*(de+1)
            for (i,j,k),a0 in T.items():
                assert not k
                d=int(a0)%prime
                if d:
                    ret[j]+=cv(d)*zz[i]
            return CC(ret)
        qa,ua=proj(Qterms,2),proj(Uterms,10)
        assert qa.degree()==2,('x leader',g.degree(),qa.degree())
        c=qa.gcd(ua)
        assert c.degree()==1,('x gcd',g.degree(),c.degree())
        X0=-c[0]/c[1]
        P=3*Z*Z-15*Z+20
        assert not (P*Z*(Z-2)).is_zero(),('z guards',g.degree())
        def S5(y):return -(y*(Z-2)**2+Z*Z-7*Z+12)/P
        R=-5*S5(X0)-3-Z
        assert not (Z*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)*X0*(X0-2)*(X0-Z)*(X0-R)).is_zero(),('clock guards',g.degree())
        def D(y):return S5(y)+(3+Z+R)/cv(5)
        def K(y):return y*(y-2)*(y-Z)
        def Er(y):return (y-1)*K(y)
        def E(y):return (y-R)*Er(y)
        def Br(y):return y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
        def B1(y):return y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
        def Bs(y):return B1(y)+(5*S5(y)+3+Z)*Br(y)
        assert D(X0).is_zero() and not D(R).is_zero(),('D guards',g.degree())
        Mr=-Bs(R)/D(R)
        assert not Mr.is_zero() and not E(X0).is_zero(),('Mr/E(x)',g.degree())
        Cstar=K(R)**2/(2*Mr)
        V=R+R*(R-1)*(2*Z+1-3*R-5*Cstar)
        assert not V.is_zero(),('V',g.degree())
        tau=V*(R-2)*(R-Z)/Mr
        denx=2*(Cstar-(X0-R)*tau)
        assert not denx.is_zero(),('M(x) pivot',g.degree())
        Mx=K(X0)**2/denx
        Wr=Mr+5*Br(R)
        Wx=Mx+5*Br(X0)
        den=Z*Z*P*(Z-2)
        ms=8*D5(Z*X)-Z*Z*P*D5(2*X)
        ls=lambda y:den*D5(2*X)+(y-2)*ms
        uu,vv=R*D5(R*X)*den+cv(3)*Wr*ls(R)/cv(2), X0*D5(X0*X)*den+cv(3)*Wx*ls(X0)/cv(2)
        assert (uu.degree(),vv.degree())==(5,5),('t leaders',g.degree(),uu.degree(),vv.degree())
        tu=uu.gcd(vv)
        assert tu.degree()==1,('t gcd',g.degree(),tu.degree())
        T=-tu[0]/tu[1]
        scale=D5(2*T)
        m=(8*D5(Z*T)/(Z*Z*P)-scale)/(Z-2)
        La=lambda y:scale+(y-2)*m
        assert not (scale*T).is_zero(),('scale',g.degree())
        def Ps(y):return -K(y)*(3*y*y-2*(Z+2)*y+2*Z)-5*Cstar*Er(y)
        delta=(Ps(X0)-tau*(Mx-5*E(X0)))/E(X0)
        def psi(y):return Cstar-(y-R)*tau-delta*D(y)

        wd=3*La(X)
        wn=-2*X*D5(T*X)
        mn=wn-5*Br(X)*wd
        poly_y=psi(X)*mn-(K(X)**2/cv(2)+delta*Bs(X))*wd
        Y2,ry=divmod(poly_y,X*(X-2)*(X-Z)*(X-R)*(X-X0))
        assert ry.is_zero() and Y2.degree()==2,('y deg',g.degree(),Y2.degree(),ry.degree())

        def JF(y):return 132*y**7/cv(7)-55*y**6+60*y**5-30*y**4+cv(20)*y**3/cv(3)-y*y/cv(2)
        Wr=Mr+5*Br(R)
        Wx=Mx+5*Br(X0)
        W2=-cv(4)/cv(3)
        Wz=-Z**3*P/cv(12)
        Gr=Mr
        Gx=Mx+5*(X0-R)*Mx*Er(R)/Mr
        reads=[(cv(2),W2,KF.zero()),(Z,Wz,KF.zero()),(R,Wr,Gr),(X0,Wx,Gx)]
        rows=[[w,y*w,y*y*w,JF(T*y),h] for y,w,h in reads]

        def det(mat):
            a=[list(row) for row in mat]
            acc=KF.one()
            for j in range(len(a)):
                k=next((k for k in range(j,len(a)) if not a[k][j].is_zero()),None)
                if k is None:return KF.zero()
                if k!=j:
                    a[k],a[j]=a[j],a[k]
                    acc=-acc
                z=a[j][j]
                acc*=z
                for i in range(j+1,len(a)):
                    c=a[i][j]/z
                    for l in range(j+1,len(a)):a[i][l]-=c*a[j][l]
            return acc

        cof=[det([o[:j]+o[j+1:] for o in rows])*(-1 if j%2 else 1)
             for j in range(5)]
        kx=(D(X)*mn+Bs(X)*wd)/E(X0)
        kr=((X-R)*mn-kx*(Mx-5*E(X0)))/Mr
        Gn=mn+5*(kx*Er(X0)+kr*Er(R))
        last=[wn,X*wn,X*X*wn,JF(T*X)*wd,Gn]
        G7=sum((c*v for c,v in zip(cof,last)),CC([]))
        assert Y2.gcd(G7).degree()==0,('y gcd',g.degree(),Y2.gcd(G7).degree())
        out.append((g.degree(),G7.degree()))


    return sorted(out)

from hashlib import sha256
dig=sha256(",".join(map(str,Tco)).encode()).hexdigest()
print('H230 ascending-coefficient SHA256',dig,flush=True)
for p,deg in [(13,(27,39,164)),(19,(2,3,5,9,13,26,26,69,77))]:
    out=run(p)
    assert out==[(d,8) for d in deg]
    print('H230',p,out,flush=True)
