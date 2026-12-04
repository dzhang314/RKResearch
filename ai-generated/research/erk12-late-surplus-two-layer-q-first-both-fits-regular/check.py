"""Both singular initial scalar fits, their degree-five charge, and all backward grids."""
from pathlib import Path
import io,contextlib,runpy
import sympy as sp
from flint import nmod_poly,nmod_mat,fq_default_poly_ctx

parent=Path(__file__).resolve().parent
def source(name):
    with contextlib.redirect_stdout(io.StringIO()):
        return runpy.run_path(str(parent/'..'/name/'replay.py'))
def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
def F(y):return y*d5(y)
def ninth():
    o=source('erk12-nineteen-protected-two-five-q-first-affine-marker-singular-nine')
    t,x=o['t'],o['x'];G=sp.Poly(o['G'],t,domain=sp.QQ)
    assert sp.gcd(sp.Poly(d5(4*t),t),sp.Poly(8*d5(3*t)-9*d5(2*t),t)).degree()==0
    assert G.degree()==35 and G.is_irreducible and G.count_roots(-sp.oo,sp.oo)==25
    p=1013;X=nmod_poly([0,1],p);c=lambda k:X[1]*k
    T=c(963);f=nmod_poly([int(v) for v in reversed(G.all_coeffs())],p)
    assert f.degree()==35 and not f(T) and f.derivative()(T)
    def obs(poly):
        a=[0]*(poly.degree(x)+1)
        for (i,j),v in poly.terms():a[i]=(a[i]+int(v)*pow(int(T),j,p))%p
        return nmod_poly(a,p)
    a,b=[obs(sp.Poly(o[k],x,t)) for k in ('an','B3')];h=a.gcd(b)
    assert (a.degree(),b.degree(),h.degree())==(2,3,1)
    x0=-h[0]/h[1]
    assert int(x0)==457
    return p,x0,c(3),c(4),T
def tenth():
    o=source('erk12-nineteen-protected-two-five-q-first-affine-marker-singular-ten')
    # The exact fmpz_mpoly factor list includes H230 as a single irreducible of degree 230.
    assert sum(f.degrees()==(230,0,0) and e==1 for f,e in o['gs'])==1
    p=1009;X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(384)
    f=nmod_poly(o['Tco'],p)
    assert f.degree()==230 and not f(Z) and f.derivative()(Z)
    def obs(terms,de):
        u=[0]*(de+1);powers=[1];zz=int(Z)
        for i in range(max(i for i,j,k in terms)): powers.append(powers[-1]*zz%p)
        for (i,j,k),a in terms.items():
            assert not k
            u[j]=(u[j]+int(a)*powers[i])%p
        return nmod_poly(u,p)
    f,g=obs(o['Qterms'],2),obs(o['Uterms'],10);h=f.gcd(g)
    assert (f.degree(),g.degree(),h.degree())==(2,10,1)
    x0=-h[0]/h[1];P=3*Z*Z-15*Z+20
    ss=lambda y:-(y*(Z-2)**2+Z*Z-7*Z+12)/P
    R=-5*ss(x0)-3-Z
    def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def F(y):return y*d5(y)
    kh=lambda u:u*(u-Z)*(u-2)
    er=kh(X)*(X-1);bb=er.integral();bc=(X*er).integral()
    dd=lambda u:ss(u)+(3+Z+R)/c(5)
    mr=-(bc(R)+(5*ss(R)+3+Z)*bb(R))/dd(R)
    cs=kh(R)**2/(2*mr);v=R+R*(R-1)*(2*Z+1-3*R-5*cs);tu=v*(R-2)*(R-Z)/mr
    mx=kh(x0)**2/(2*(cs-(x0-R)*tu));wr=mr+5*bb(R);wx=mx+5*bb(x0)
    l0=d5(2*X);l1=(8*d5(Z*X)/(Z*Z*P)-l0)/(Z-2)
    mm=lambda u:l0+(u-2)*l1
    f=R*d5(R*X)+c(3)*wr*mm(R)/c(2);g=x0*d5(x0*X)+c(3)*wx*mm(x0)/c(2);h=f.gcd(g)
    assert (f.degree(),g.degree(),h.degree())==(5,5,1)
    T=-h[0]/h[1]
    assert [int(v) for v in (x0,R,T)]==[6,344,205]
    return p,x0,Z,R,T
def forward(p,x0,Z,R,T):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k
    P=3*Z*Z-15*Z+20;s=d5(2*T);k=(8*d5(Z*T)/(Z*Z*P)-s)/(Z-2)
    assert k and T
    e=2-s/k;assert F(T*e)
    L=lambda y:s+(y-2)*k
    wd=3*L(X);wn=-2*X*d5(T*X)
    K=X*(X-2)*(X-Z);Er=(X-1)*K;E=(X-R)*Er
    Br=Er.integral();B1=(X*Er).integral();S5=-(X*(Z-2)**2+Z*Z-7*Z+12)/P
    D=S5+(3+Z+R)/c(5);Bs=B1+(5*S5+3+Z)*Br;mn=wn-5*Br*wd

    mr=mn(R)/wd(R);mx=mn(x0)/wd(x0)
    assert mr and mx and E(x0)
    Cs=K(R)**2/(2*mr);V=R+R*(R-1)*(2*Z+1-3*R-5*Cs)
    tau=V*(R-2)*(R-Z)/mr;Ps=-K*K.derivative()-5*Cs*Er
    delta=(Ps(x0)-tau*(mx-5*E(x0)))/E(x0)
    psi=Cs-(X-R)*tau-delta*D
    yy,rem=divmod(psi*mn-(K*K/c(2)+delta*Bs)*wd, K*(X-R)*(X-x0))
    assert not rem and yy.degree()==2
    roots=yy.roots();assert len(roots)==2 and all(n==1 for y,n in roots)
    a,b=sorted([y for y,n in roots],key=int)
    ud=(Ps-delta*E)*wd-tau*(mn-5*E*wd)
    assert all(wd(y) and ud(y) for y in (a,b))
    def JF(y):return 132*y**7/c(7)-55*y**6+60*y**5-30*y**4+20*y**3/c(3)-y*y/c(2)
    rows=[]
    for u in [c(2),Z,R,x0,a,b]:
        w=wn(u)/wd(u);m=mn(u)/wd(u)
        # Recover literal grade-seven donor projection on virgin inlet stage; the first four old rows precede the highest input.
        if u==2 or u==Z: gh=c(0)
        elif u==R: gh=mr
        elif u==x0:gh=mx+5*(x0-R)*mx*Er(R)/mr
        else:
            kx=(D(u)*m+Bs(u))/E(x0);kr=((u-R)*m-kx*(mx-5*E(x0)))/mr
            gh=m+5*(kx*Er(x0)+kr*Er(R))
        rows.append([w,u*w,u*u*w,JF(T*u),gh])
    dt=[nmod_mat([[int(v) for v in r] for r in rows[:4]+[rows[i]]],p).det() for i in (4,5)]
    assert all(dt)
    early=[0]+[int(T*u) for u in [c(2),Z,R,x0,a,b]]
    assert len(set(early))==7 and 1 not in early and all((2*u-1)%p not in early for u in early)
    return [int(v) for v in (x0,e,mr,mx,Cs,V,tau,delta,a,b,ud(a),ud(b),*dt)],early
def testgrid(p,t,e,early):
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

for mode,get,pivots,known,basis in [
    ('ninth',ninth,[457,920,4,455,8,477,745,539,875,925,169,268,488,524],[0,913,863,813,449,822,348],[[566,34,42,0,1],[915,342,782,1],[0,582,565],[0,495,28]]),
    ('tenth',tenth,[6,118,267,93,55,874,296,68,107,218,731,102,723,383],[0,410,18,899,221,746,294],[[504,514,196,0,1],[860,441,231,1],[0,210,1008],[0,964,623]])]:
    p,x0,Z,R,T=get()
    vals,early=forward(p,x0,Z,R,T)
    assert vals==pivots and early==known
    params,n=testgrid(p,int(T),vals[1],early)
    assert params==basis and n==20
    print(mode,'fit:',p,'t,z,r,x',*map(int,(T,Z,R,x0)),'charge',*vals[10:12],'rank determinants',*vals[12:14],'20 incompatible reverse grids')
