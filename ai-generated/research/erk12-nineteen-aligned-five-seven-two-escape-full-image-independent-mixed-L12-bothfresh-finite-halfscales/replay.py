import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import *
Ns=[]
C=flint.fmpq_mpoly_ctx.get(['t','u','X']);t,u,X=C.gens();p=2*t;q=1-2*u
f=X**2*(X-p)**2;g=(1-X)**2*(X-q)**2
def intX(h,k):
    d={}
    for (i,j,l),v in h.to_dict().items():
        if k==0:d[(i,j,0)]=d.get((i,j,0),flint.fmpq(0))+v/(l+1)
        else:d[(i,j,l+k)]=v/math.prod(range(l+1,l+k+1))
    return C.from_dict(d)
Lden=intX(g*intX(f,2),0);Lnum=intX(g*intX(X*f,2),0)
ZC=flint.fmpz_mpoly_ctx.get(['t','u','a']);tz,uz,a=ZC.gens()
def ints(ps,ctx=ZC):
    den=math.lcm(*(int(v.q)for h in ps for v in h.to_dict().values()))
    ds=[{k[:len(ctx.gens())]:int(v.p)*(den//int(v.q))for k,v in h.to_dict().items()}for h in ps]
    h=math.gcd(*(v for d in ds for v in d.values()))
    return [ctx.from_dict({k:v//h for k,v in d.items()})for d in ds]
Ld,Ln=ints([Lden,Lnum])
assert Ln==3960*tz**2*uz**2-1320*tz**2*uz+132*tz**2-1760*tz*uz**2+528*tz*uz-48*tz+220*uz**2-60*uz+5
assert Ld==10560*tz**2*uz**2-3960*tz**2*uz+440*tz**2-3960*tz*uz**2+1320*tz*uz-132*tz+440*uz**2-132*uz+12
print('paid lambda numerator/denominator exact bidegree(2,2)')
def prim(h,ctx):
    d={k[:len(ctx.gens())]:int(v)for k,v in h.to_dict().items()};g=math.gcd(*d.values());return ctx.from_dict({k:v//g for k,v in d.items()})
Tz=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=Tz.gens()
Dder=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
# Null forward model pi from reflected fresh functional ell_r.
r=a
Bi=[[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]]
ell=[1-r]+[j*(2*uz)**(j-1)for j in range(2,6)]
pi=[sum((Bi[j][i]*ell[i]for i in range(5)),ZC.constant(0))for j in range(5)]
p=2*tz;pp=sum((pi[j]*p**(j+1)for j in range(5)),ZC.constant(0));pd=sum(((j+1)*pi[j]*p**j for j in range(5)),ZC.constant(0));p1=pi[0]
Dlambda=132*Ln**5-330*Ln**4*Ld+300*Ln**3*Ld**2-120*Ln**2*Ld**3+20*Ln*Ld**4-Ld**5
Pilambda=sum((pi[j]*Ln**(j+1)*Ld**(4-j)for j in range(5)),ZC.constant(0))
C1=Df(p)*Pilambda-pp*Dlambda
# exact remove lambda-p factor (nonzero); maybe D(p) further factor
C1,rem=divmod(C1,Ln-p*Ld);assert not rem
# rank3 + tail L' root x=lambda implies polynomial quadratic lacking rho_f
C2=((Ln-p*Ld)*pp-Ln*p*Df(p)*p1)*pd+Ln*p*pp*Dder(p)*p1

assert C1.degrees()==(12,12,1) and C2.degrees()==(12,10,2)
H=C1.resultant(C2,'a');assert H.degrees()==(36,26,0)
guard=tz*uz**2*Df(p)*Ln**2*(p*Ld-Ln)
H0,rem=divmod(H,guard);assert not rem and H0.degrees()==(23,18,0)
HH=prim(H0,Tz);assert HH.degrees()==(23,18)


def eva(P,pr,t0,u0):
    return sum(int(v)*pow(t0,k[0],pr)*pow(u0,k[1],pr)for k,v in P.to_dict().items())%pr
def invp(a,m,pr):
    d,q,_=a.xgcd(m)
    if d.degree()!=0:return None
    return q*pow(int(d[0]),-1,pr)%m
def det3(A,pr):
    return sum((-1)**sum(p[i]>p[j]for i in range(3)for j in range(i+1,3))*math.prod(A[i][j]for i,j in enumerate(p))for p in itertools.permutations(range(3)))%pr
def try_point(pr,t0,u0):
    if eva(HH,pr,t0,u0):return None
    if t0==0 or u0==0:return None
    x=flint.nmod_poly([0,1],pr);D=Df(x);assert D.degree()==5
    p0=2*t0%pr;q0=(1-2*u0)%pr
    ln=eva(Ln,pr,t0,u0);ld=eva(Ld,pr,t0,u0)
    if not ld*ln%pr:return None
    lam=ln*pow(ld,-1,pr)%pr
    if len({lam,p0,q0})!=3:return None
    Hd=(x-p0)*(x-q0)*(x-lam)
    Hdi=invp(Hd,D,pr)
    if Hdi is None:return None
    c1=m2u(C1,pr,2,{0:t0,1:u0})
    if c1.degree()!=1:return None
    rr=linr(c1,pr)
    if rr==0:return None
    c2=m2u(C2,pr,2,{0:t0,1:u0})
    assert c2(rr)==0
    pd0=int(m2u(pd,pr,2,{0:t0,1:u0})(rr));p10=int(m2u(p1,pr,2,{0:t0,1:u0})(rr))
    if p10==0:return None
    rho=pd0*pow(p10,-1,pr)%pr
    if rho==0:return None
    # Fresh harmonic hulls (scaled exact reciprocal relation).
    def hull(t,r,reflected):
        h=(20*t-2-t*int(D.derivative()(2*t%pr))*pow(r,-1,pr))%pr
        m=(r-1+2*h)%pr
        if m==0:return None
        X0=1-x if reflected else x
        H0=(X0-t)*(X0*X0-math.prod([4,t,h,pow(m,-1,pr)])*X0+4*t*t*pow(m,-1,pr))
        return H0*pow(int(H0[3]),-1,pr),h,m
    hf=hull(t0,rho,False);hr=hull(u0,rr,True)
    if hf is None or hr is None:return None
    Hf,h1,m1=hf;Hr,h2,m2=hr
    F=x*x*(p0-x);G=(1-x)**2*(x-q0)
    fi=invp(F,Hf,pr)
    if fi is None or G.gcd(Hr).degree()!=0:return None
    K=42*x*x*(1-x)**2*D.derivative();Z=K*Hdi%D
    TZ=Z*fi%Hf;TD=D*fi%Hf
    cols=[G*TZ%Hr,G*TD%Hr,-Z%Hr,-D%Hr]
    M=[[int(v[i])for v in cols]for i in range(3)]
    N=[(-1)**j*det3([[v for h,v in enumerate(r) if h!=j]for r in M],pr)%pr for j in range(4)]
    gate=(N[0]*N[3]-N[1]*N[2])%pr
    if gate:return {'pr':pr,'t':t0,'u':u0,'lambda':lam,'rho':rho,'rho_bar':rr,'Hf':aslist(Hf),'Hr':aslist(Hr),'Z':aslist(Z),'TZ':aslist(TZ),'TD':aslist(TD),'M':M,'N':N,'gate':gate,'p1':p10,'c1':aslist(c1)}
    return None

assert max(sum(int(z)for z in key)for key in HH.to_dict())==41
pr=13
ctx=flint.nmod_mpoly_ctx.get(['t','u'],pr)
hm=ctx.from_dict({key:int(v)%pr for key,v in HH.to_dict().items()})
assert max(sum(int(z)for z in key)for key in hm.to_dict())==41 and hm.degrees()==(23,18)
# Primitivity in t over F13[u]: rule out every factor depending only on u.
content=flint.nmod_poly([0],pr)
for i in range(24):
    h=flint.nmod_poly([int(HH.to_dict().get((i,j),0))for j in range(19)],pr)
    content=content.gcd(h)
assert aslist(content)==[1]
poss=set(range(24))
for u0,expected in [(1,[1,1,5,7,9]),(3,[2,21]),(8,[4,9,10])]:
    f=m2u(HH,pr,0,{1:u0});assert f.degree()==23
    unit,fac=f.factor();prod=flint.nmod_poly([unit],pr);ds=[]
    for h,e in fac:
        assert e==1;irred_check(h,pr);prod*=h;ds.append(h.degree())
    assert prod==f and sorted(ds)==expected
    poss2={0}
    for d in ds:poss2|={x+d for x in poss2}
    poss&=poss2
    print('T0 mod13 specialize u',u0,'factor degrees',sorted(ds),'possible t-degrees',len(poss))
assert poss=={0,23}
print('T0 irreducible mod13, full total degree41 and primitive t content')
r=try_point(13,7,1);assert r=={'pr':13,'t':7,'u':1,'lambda':2,'rho':11,'rho_bar':12,'Hf':[11,4,6,1],'Hr':[0,12,12,1],'Z':[6,9,12,12,6],'TZ':[5,9,12],'TD':[1,3,3],'M':[[5,1,7,1],[9,3,12,6],[12,3,3,6]],'N':[1,7,9,3],'gate':5,'p1':4,'c1':[11,11]}
print('regular mod13 point t7,u1: lambda2, rho11/12, C1 leader11, pi prime origin4; inverse guards earned')
print('signed minor vector [1,7,9,3], necessary mixed singleton gate value5 nonzero')
print('mixed L12 bothfresh half-scale pairs confined to finite algebraic set; exceptional coefficient fibers not claimed finite')
