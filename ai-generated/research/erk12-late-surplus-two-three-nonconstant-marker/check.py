from pathlib import Path
import io,contextlib,runpy
import sympy as sp
from flint import nmod_poly,nmod_mat,fq_default_poly_ctx
def init():
    global pol,Gco
    with contextlib.redirect_stdout(io.StringIO()):
        source=Path(__file__).resolve().parent.parent
        runpy.run_path(str(source/'erk12-nineteen-protected-two-five-q-first-constant-marker-projection'/'replay.py'),run_name='__main__')
        old=runpy.run_path(str(source/'erk12-nineteen-protected-two-five-q-first-constant-marker-large'/'replay.py'),run_name='__main__')
    Gco=[int(v) for v in old['factors'][566].coeffs()]
    pol={k:v.to_dict() for k,v in {"F1":old['fp'](old['f1']),"F2":old['fp'](old['f2']),"A2":old['fp'](old['a2']),"Zq":old['fp'](old['Zq']),"R3":old['R3'],"Umain":old['big']}.items()}
    assert len(Gco)==567
def at(p,zval):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k;Z=c(zval)
    def obs(name,ind,R=c(0),T=c(0)):
        data=pol[name];pars=[Z,R,T,c(0)];n=max(m[ind] for m in data);a=[0]*(n+1)
        powv=[[pow(int(val),i,p) for i in range(max(m[l] for m in data)+1)] for l,val in enumerate(pars)]
        for m,w in data.items():
            v=int(w)%p
            for l in range(4):
                if l!=ind:v=v*powv[l][m[l]]%p
            a[m[ind]]=(a[m[ind]]+v)%p
        return nmod_poly(a,p)
    f,g=obs('F1',2),obs('Umain',2);h=f.gcd(g);assert f.degree()==5 and h.degree()==1
    T=-h[0]/h[1]
    f,g=obs('F2',1,T=T),obs('R3',1,T=T);h=f.gcd(g);assert f.degree()==5 and h.degree()==1
    R=-h[0]/h[1]
    f,g=obs('A2',3,R,T),obs('Zq',3,R,T);h=f.gcd(g);assert (f.degree(),g.degree(),h.degree())==(2,3,1);x0=-h[0]/h[1]
    V=test(p,Z,R,T,x0)
    early=[0]+[int(T*u) for u in (2,Z,R,x0,c(V[5]),c(V[6]))]
    return V,early
def test(p,Z,R,T,x0):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k
    P=3*Z*Z-15*Z+20
    def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def F(y):return y*d5(y)
    s=d5(2*T);k=(8*d5(Z*T)/(Z*Z*P)-s)/(Z-2)
    assert not k and T and s
    e=c(0)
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
init()
p=1051;z0=675
base=nmod_poly(Gco,p)
assert base.degree()==566 and not base(z0) and base.derivative()(z0)
values,early=at(p,z0)
assert values==[675,674,347,261,0,650,917,1006,599,619,1010]
assert early==[0,694,903,556,181,636,797]
print('constant marker: G566 mod 1051 has z,r,t,x=675,674,347,261; charge 1006,599; genuine rank determinants 619,1010')
X=nmod_poly([0,1],p)
E=X*0+1
for h in early:E*=X-h
d0=nmod_poly([273,62,1015,0,1],p); d1=nmod_poly([912,224,76,1],p)
t0=nmod_poly([0,531,832],p);t1=nmod_poly([0,647,74],p)
q=X*0+1
def F(x):return x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)
def comp(f,y):return sum((int(a)*y**j for j,a in enumerate(f.coeffs())),y*0)
def inv(n):return pow(n,-1,p)
mom=[(inv(j+1)-inv(42))%p for j in range(6)]
lob=X*0
for j,a in enumerate([-1,20,-120,300,-330,132],1):
    for i in range(j):lob+=a*mom[i]*X**(j-1-i)
assert all(not ((lob*E*d+q*q*t)%F(X)) for d,t in [(d0,t0),(d1,t1)])
assert d0.gcd(d1).degree()==0 and len(set(early))==7
half=2*X-1;six,rem=divmod(d0*comp(d1,half)-d1*comp(d0,half),X-1)
assert not rem and six.degree()==6 and six(1) and six.gcd(d1).degree()==0
jobs=[(1,'base',i) for i in early]+[(1,'base',(i+1)*inv(2)%p) for i in early]
for f,m in six.factor()[1]:
    assert m==1
    jobs.append((f.degree(),'factor',f))
result=[];exceptional=[]
for degree,mode,v in jobs:
    ctx=fq_default_poly_ctx(p,degree,'u',fq_type='FQ_NMOD');field=ctx.base_field()
    embed=lambda h:ctx([int(a) for a in h.coeffs()])
    if mode=='base':roots=[field(v)]
    else:
        roots=[u for u,k in embed(v).roots() if k==1]
        assert len(roots)==v.degree()
    Y=ctx([0,1])
    E0,D0,D1,T0,T1,Q=map(embed,(E,d0,d1,t0,t1,q))
    for u in roots:
        v0=2*u-1
        assert u!=v0
        pivot=u if E0(u)!=0 else v0
        assert D1(pivot)!=0
        par=-D0(pivot)/D1(pivot)
        H=E0*(D0+par*D1)
        assert H(u)==H(v0)==0
        if u==0 or v0==0:
            exceptional.append('zero half' if u==0 else 'zero double')
            continue
        assert F(u)!=0
        T=T0+par*T1
        N=(1-Y)**2*(v0-Y)*T*Q
        C,rem=divmod(F(u)*N-N(u)*F(Y),Y*(Y-u))
        assert rem.is_zero() and C.degree()<=4
        J,rem=divmod(H,Y*(Y-u)*(Y-v0))
        assert rem.is_zero() and J.degree()==8
        result.append(C.gcd(J).degree())
assert sorted(exceptional)==['zero double','zero half'] and result==[0]*18
print('constant Q=1 Cauchy pencil: both zero half/double alternatives violate physical count')
print('remaining 18: the quartic and octic have gcd degree 0 on every choice, whereas a tableau requires degree at least 2')
