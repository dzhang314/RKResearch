#!/usr/bin/env python3
"""Exact two-component projection, full-rank six-clean probe and reverse obstruction at a simple place."""
from functools import reduce
from math import gcd
import sympy as s
import flint

z,r,t,x,Y=s.symbols("z r t x Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y))
B1=J(Y*Er(Y))
Bstar=B1+La(Y)*Br
Q=s.factor(12*P*Bstar/(Y**2*(Y-2)*(Y-z)))
Mr=s.factor(-Bstar.subs(Y,r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*tau)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
a2,a_den=s.fraction(A)
a2=s.Poly(a2,z,r,x).primitive()[1].as_expr()
assert (s.degree(a2,z),s.degree(a2,r),s.degree(a2,x))==(8,4,2)
assert not a_den.has(x)
assert s.cancel(A0.subs(x,r))==0

D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
S0=z*z*P*(z-2)
L=lambda y:S0*D5(2*t)+(y-2)*(8*D5(z*t)-z*z*P*D5(2*t))
Je=J(E(Y))
Sm=lambda u:s.factor(u*D(u)*D5(t*u)*S0-s.Rational(3,2)*Je.subs(Y,u)*L(u))
fr=next(f for f,m in s.factor_list(s.fraction(Sm(r))[0])[1] if s.degree(f,t)==5)
raw=s.Poly(Sm(x),z,r,t,x).clear_denoms(convert=True)[1].primitive()[1].as_expr()
Zq,rem=s.div(raw,x*(x-2)*(x-z)*(x-r),x)
Zq=s.Poly(Zq,z,r,t,x).primitive()[1].as_expr()
ctx=flint.fmpz_mpoly_ctx.get(("z","r","t","x"),"lex")
def fp(f):return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,r,t,x).terms()})
def pri(f):
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return ctx.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
R3=pri(fp(a2).resultant(fp(Zq),"x"))
Ra=pri(fp(fr).resultant(R3,"t"))

M135=next(f for f,m in Ra.factor()[1] if f.degrees()==(135,85,0,0))
S2=next(f for f,m in Ra.factor()[1] if f.degrees()==(8,2,0,0))
u0=(P*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
q0=s.Poly(s.fraction(s.cancel(Q.subs(Y,u0)))[0],z,r).primitive()[1].as_expr()
assert S2.gcd(fp(q0)).degrees()==S2.degrees()==fp(q0).degrees()
ra_check=fp(z**25*(z-2)**10*r**5)*S2**5*M135
assert Ra.gcd(ra_check).degrees()==Ra.degrees()==ra_check.degrees()
assert M135.degrees()==(135,85,0,0) and S2.degrees()==(8,2,0,0)
assert len(Ra.factor()[1])==5
# These are actual irreducible primitive factors, not names for arbitrary projections.
assert all(len(q.factor()[1])==1 and q.factor()[1][0][1]==1 for q in (M135,S2))
Z0,R0,T0,X0=ctx.gens()
P0=3*Z0*Z0-15*Z0+20;d0=P0*(3+Z0+R0)-5*(Z0*Z0-7*Z0+12);d1=-5*(Z0-2)**2
def cf(a,i,j=3):
 return ctx.from_dict({tuple(0 if h==j else u for h,u in enumerate(m)):v for m,v in a.to_dict().items() if m[j]==i})
def quotient(u):
 n=int(u.degrees()[3])
 hs=[cf(u,j) for j in range(n+1)]
 num=hs[n];q=num
 for i in range(n-1,0,-1):
    num=d1**(n-i)*hs[i]-d0*num
    q=d1*q*X0+num
 rem=d1**n*hs[0]-d0*num
 return pri(q),rem

# Synthetic division by d1*x+d0; its slope is a known unit at
# the actual normalized z.
a1,ar=quotient(fp(a2))
assert ar.gcd(S2).degrees()==S2.degrees()

# d1^2 A2 = (d1 x + d0) * (linear) + ar, up to primitive nonzero rational scaling.
assert pri(fp(a2)*d1**2-ar) in (pri((d1*X0+d0)*a1),-pri((d1*X0+d0)*a1))
C3=pri(a1.resultant(fp(Zq),"x"));PZ=pri(fp(fr).resultant(C3,"t"));Pi=pri(S2.resultant(PZ,"r"))
assert (C3.degrees(),PZ.degrees(),Pi.degrees())==((38,15,5,0),(210,95,0,0),(1015,0,0,0))
print('primitive regular projection: irreducible (8,2) and (135,85); first component has nonzero physical z-projection of degree 1015',flush=True)
pol={k:v.to_dict() for k,v in dict(M=M135,S2=S2,fr=fp(fr),R3=R3,A=fp(a2),Zq=fp(Zq)).items()}
from flint import nmod_poly,nmod_mat,fq_default_poly_ctx
def trial(p,z0):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(z0)
    def obs(name,ind,R=c(0),T=c(0)):
        data=pol[name];pars=[Z,R,T,c(0)];n=max(m[ind] for m in data);a=[0]*(n+1)
        powv=[[pow(int(val),i,p) for i in range(max(m[l] for m in data)+1)] for l,val in enumerate(pars)]
        for m,w in data.items():
            v=int(w)%p
            for l in range(4):
                if l!=ind:v=v*powv[l][m[l]]%p
            a[m[ind]]=(a[m[ind]]+v)%p
        return nmod_poly(a,p)
    M=obs('M',1);S2=obs('S2',1)
    assert M.degree()==85 and not M(187) and M.derivative()(187) and S2(187)
    print('simple curve point p=1009: z=6,r=187; derivative',int(M.derivative()(187)),'and other-factor value',int(S2(187)),flush=True)
    for R,ex in M.roots():
        if int(R)!=187:continue
        assert R not in (0,1,2,Z) and ex==1 and S2(R)
        f,g=obs('fr',2,R),obs('R3',2,R);h=f.gcd(g)
        if (f.degree(),g.degree(),h.degree())!=(5,10,1):continue
        T=-h[0]/h[1]
        f,g=obs('A',3,R,T),obs('Zq',3,R,T);h=f.gcd(g)
        if (f.degree(),g.degree(),h.degree())!=(2,3,1):continue
        x0=-h[0]/h[1]
        yield test(p,Z,R,T,x0)
def test(p,Z,R,T,x0):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k
    P=3*Z*Z-15*Z+20
    def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def F(y):return y*d5(y)
    s=d5(2*T);k=(8*d5(Z*T)/(Z*Z*P)-s)/(Z-2)
    assert k and T
    e=2-s/k;assert F(T*e)
    L=lambda y:s+(y-2)*k
    wd=3*L(X);wn=-2*X*d5(T*X)
    K=X*(X-2)*(X-Z);Er=(X-1)*K;E=(X-R)*Er
    Br=Er.integral();B1=(X*Er).integral();S5=-(X*(Z-2)**2+Z*Z-7*Z+12)/P
    D=S5+(3+Z+R)/c(5);Bs=B1+(5*S5+3+Z)*Br;mn=wn-5*Br*wd
    mr=mn(R)/wd(R);mx=mn(x0)/wd(x0)
    assert mr and mx and E(x0) and D(x0) and D(R)
    Cs=K(R)**2/(2*mr);V=R+R*(R-1)*(2*Z+1-3*R-5*Cs)
    tau=V*(R-2)*(R-Z)/mr;Ps=-K*K.derivative()-5*Cs*Er
    delta=(Ps(x0)-tau*(mx-5*E(x0)))/E(x0);psi=Cs-(X-R)*tau-delta*D
    yy,rem=divmod(psi*mn-(K*K/c(2)+delta*Bs)*wd, K*(X-R)*(X-x0))
    assert not rem and yy.degree()==2
    roots=yy.roots();assert len(roots)==2 and all(n==1 for u,n in roots)
    a,b=sorted([y for y,n in roots],key=int)
    ud=(Ps-delta*E)*wd-tau*(mn-5*E*wd)
    assert all(E(y)*wd(y)*ud(y)*(y-x0) for y in (a,b))
    def JF(y):return 132*y**7/c(7)-55*y**6+60*y**5-30*y**4+20*y**3/c(3)-y*y/c(2)
    rows=[]
    for u in [c(2),Z,R,x0,a,b]:
        w=wn(u)/wd(u);m=mn(u)/wd(u)
        if u==2 or u==Z: gh=c(0)
        elif u==R: gh=mr
        elif u==x0:gh=mx+5*(x0-R)*mx*Er(R)/mr
        else:
            kx=(D(u)*m+Bs(u))/E(x0);kr=((u-R)*m-kx*(mx-5*E(x0)))/mr
            gh=m+5*(kx*Er(x0)+kr*Er(R))
        rows.append([w,u*w,u*u*w,JF(T*u),gh])
    det=lambda matrix:nmod_mat([[int(v) for v in row] for row in matrix],p).det()
    dt=[det([w[:5] for w in rows[:4]+[rows[i]]]) for i in (4,5)];assert all(dt)
    return [int(n) for n in (Z,R,T,x0,e,a,b,ud(a),ud(b),*dt)]
def testgrid(p,t,e,early):
 assert len(set(early))==7 and 1 not in early and all((2*w-1)%p not in early for w in early)
 Y=nmod_poly([0,1],p); inv=lambda x:pow(int(x),-1,p)
 F=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
 E=Y*0+1
 for w in early:E*=Y-w
 fix=F(Y)
 Q=Y-(t*e)%p
 fx=[-1,20,-120,300,-330,132]
 mom=[(inv(i+1)-inv(42))%p for i in range(6)]
 lob=Y*0
 for j,a in enumerate(fx,1):
     for i in range(j):lob+=a*mom[i]*Y**(j-1-i)
 gg,qq,_=(Q**2).xgcd(fix)
 assert gg.degree()==0
 uu=[(-lob*E*Y**i*(qq/gg[0]))%fix for i in range(5)]
 left=nmod_mat([[int(uu[i][j]) for i in (0,1,2)] for j in (3,4,5)],p)
 assert left.det()
 def pencil(i):
     z=left.solve(nmod_mat([[-int(uu[i][j])] for j in (3,4,5)],p))
     q=Y**i+sum((int(z[j,0])*Y**j for j in range(3)),Y*0)
     tt=uu[i]+sum((int(z[j,0])*uu[j] for j in range(3)),Y*0)
     assert (lob*E*q+Q**2*tt)%fix==0 and tt.degree()<=2 and not tt(0)
     return q,tt
 d0,t0=pencil(4)
 d1,t1=pencil(3)
 params=[list(map(int,f.coeffs())) for f in (d0,d1,t0,t1)]
 assert d0.gcd(d1).degree()==0
 half=2*Y-1
 def comp(f,x):return sum((int(co)*x**k for k,co in enumerate(f.coeffs())),x*0)
 double,rem=divmod(d0*comp(d1,half)-d1*comp(d0,half),Y-1)
 assert not rem and double.degree()==6 and double(1) and double.gcd(d1).degree()==0
 # If a half comes from the sextic,
 # the remaining unknown quartic divides into two known and two unknown roots.
 cases=[('base',z,6) for z in early]+[('base',(z+1)*inv(2)%p,6) for z in early]
 for f,m in double.factor()[1]:
     assert m==1
     cases.append(('algebraic',f,2*f.degree()))

 count=0
 for mode,v0,degree in cases:
     Ctx=fq_default_poly_ctx(p,degree,'z',fq_type='FQ_NMOD')
     field=Ctx.base_field()
     embed=lambda f:Ctx([int(c) for c in f.coeffs()])
     if mode=='base':halves=[field(v0)]
     else:
         split_factor=embed(v0).roots()
         assert len(split_factor)==v0.degree() and all(m==1 for z,m in split_factor)
         halves=[z for z,m in split_factor]
     a,b,q,T0,T1=map(embed,(d0,d1,Q,t0,t1))
     e=[field(z) for z in early]
     for u in halves:
         v=2*u-1
         assert u!=v
         pivot=v if u in e else u
         assert b(pivot)!=0
         parameter=-a(pivot)/b(pivot)
         roots=(a+b*parameter).roots()
         assert len(roots)==4 and all(m==1 for z,m in roots)
         nodes=e+[z for z,m in roots]
         assert all(z not in nodes[:i] for i,z in enumerate(nodes))
         assert u in nodes and v in nodes and field(1) not in nodes
         T=T0+T1*parameter
         ratios=[]
         for z in nodes:
             if z==0 or z==v:continue
             den=F(z)
             if den==0:
                 assert v==0 and z==u and 2*u==1 and T(z)==0
                 continue
             num=(1-z)**2*(v-z)*T(z)*q(z)
             assert num!=0
             val=num/den
             assert val not in ratios
             ratios.append(val)
         assert len(ratios)==9
         count+=1
 assert count==20
 return params, count


p=1009
w,=list(trial(p,6))
assert w==[6,187,1004,230,113,258,555,834,687,163,118]
zv,rv,tv,xv,e,a,b,*_=w
nodes=[0]+[tv*val%p for val in (2,zv,rv,xv,a,b)]
assert nodes==[0,999,979,74,868,728,252]
params,count=testgrid(p,tv,e,nodes)
assert params==[[976,415,806,0,1],[895,401,263,1],[0,969,1005],[0,1006,605]] and count==20
print('forced t,x,e=1004,230,113; two roots=258,555; charge numerators=834,687; clean determinants=163,118')
print('seven known roots, no doubled known pair; all 20 finite integral grids contradict measured backward ratios')
