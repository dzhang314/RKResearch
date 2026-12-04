from pathlib import Path
import io,contextlib,runpy
import sympy as sp
from flint import nmod_poly,nmod_mat,fq_default_poly_ctx
def init():
    global z,r,t, polys,Gco
    with contextlib.redirect_stdout(io.StringIO()):old=runpy.run_path(str(Path(__file__).resolve().parent/'../erk12-nineteen-protected-two-five-q-first-affine-marker-regular-old3-repeat/replay.py'))
    z,r,t=[old[k] for k in ('z','r','t')]
    g=sp.Poly(old['H175'],z)
    assert g.degree()==175
    Gco=[int(v) for v in reversed(g.all_coeffs())]
    polys=[sp.Poly(old[k],z,r,t) for k in ('A1','M20','fr','fx')]
def at(p,zval):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(zval)
    def obs(f,ind,R=None):
        n=f.degree((z,r,t)[ind]);a=[0]*(n+1)
        for u,w in f.terms():a[u[ind]]=(a[u[ind]]+int(w)*pow(int(Z),u[0],p)*(1 if R is None else pow(int(R),u[1],p)))%p
        return nmod_poly(a,p)
    f,g=[obs(a,1) for a in polys[:2]];h=f.gcd(g);assert (f.degree(),g.degree(),h.degree())==(4,20,1)
    R=-h[0]/h[1]
    f,g=[obs(a,2,R) for a in polys[2:]];h=f.gcd(g);assert (f.degree(),g.degree(),h.degree())==(5,5,1)
    T=-h[0]/h[1]
    def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def F(y):return y*d5(y)
    P=3*Z*Z-15*Z+20
    s=d5(2*T);k=(8*d5(Z*T)/(Z*Z*P)-s)/(Z-2)
    assert k and T
    e=2-s/k;assert F(T*e)
    Wd=3*(s+(X-2)*k);Wn=-2*X*d5(T*X);wr=Wn(R)/Wd(R)
    K=X*(X-2)*(X-Z);Er=(X-1)*K;E=(X-R)*Er
    S5=-(X*(Z-2)**2+Z*Z-7*Z+12)/P;D=S5+(3+Z+R)/c(5)
    B=E.integral();B1=(X*E).integral()
    assert D(R) and D(c(1))
    pre=D*Wn+B*Wd; qq,rem=divmod(pre,E)
    assert not rem and qq.degree()==2
    roots=qq.roots();assert len(roots)==2 and all(m==1 for u,m in roots)
    a,b=sorted([u for u,m in roots],key=int);assert E(a)*E(b)
    mr=wr-5*Er.integral()(R)
    S=K(R)**2/(2*mr);V=R+R*(R-1)*(2*Z+1-3*R-5*S)
    m1=(R*R-V)/c(2);m2=(R**3-V)/c(3);m3=(R**4+V*(R-2))/c(4)
    m4=(Z+3)*m3-(3*Z+2)*m2+2*Z*m1
    wu=R**5-5*m4+V*(R*R+R-3)
    cc=[c(1),c(2),Z,R];vv=[c(1),c(-4),Z*Z*(2-Z),V]
    ww=[c(0),c(0),Z*Z*(Z-1)*(3*Z-7)/c(3),wu]
    mat=nmod_mat([[int(v),int(z*v),int(z*z*v),int(w-Wn(z)/Wd(z))] for z,v,w in zip(cc,vv,ww)],p)
    d10=mat.det();assert d10
    def JF(y):return 132*y**7/c(7)-55*y**6+60*y**5-30*y**4+20*y**3/c(3)-y*y/c(2)
    rows=[]
    for y in [c(2),Z,R,c(1),a,b]:
        w=Wn(y)/Wd(y)
        rows.append([w,y*w,y*y*w,JF(T*y),B1(y)])
    dt=[nmod_mat([[int(v) for v in q] for q in rows[:4]+[rows[i]]],p).det() for i in (4,5)]
    assert all(dt)
    early=[0]+[int(T*u) for u in [c(2),Z,R,c(1),a,b]]
    assert len(set(early))==7 and 1 not in early and all((2*w-1)%p not in early for w in early)
    return [int(v) for v in (Z,e,R,a,b,d10,E(a),E(b),*dt,T)],early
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

init()
p=1049;z0=740
g=nmod_poly(Gco,p)
assert g.degree()==175 and not g(z0) and g.derivative()(z0)
values,known=at(p,z0)
assert values==[740,1027,472,255,570,139,320,887,773,775,254]
assert known==[0,508,189,302,254,781,18]
basis,n=testgrid(p,values[-1],values[1],known)
assert basis==[[138,788,646,0,1],[955,175,806,1],[0,349,535],[0,491,647]] and n==20
print('H175 mod 1049: z,r,t 740,472,254; four contrast det 139; both E-read pivots 320,887; both F7 determinants 773,775; all 20 reverse grids excluded')
