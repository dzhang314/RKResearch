import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math
from gates import Df,aslist,irred_check
C=flint.fmpz_mpoly_ctx.get(['t','u','w','l']);t,u,w,l=C.gens();I=C.constant
Q=flint.fmpq_mpoly_ctx.get(['t','u','w','l','X']);T,U,W,L,X=Q.gens()
def prim(P):
    if not P:return P
    return P//math.gcd(*map(int,P.to_dict().values()))
def rational(P):
    cs=P.to_dict();den=math.lcm(*(int(v.q)for v in cs.values()))
    return prim(C.from_dict({k[:4]:int(v.p)*(den//int(v.q))for k,v in cs.items()}))
f=X**2*(X-2*T)**2;g=(1-X)*(1-X-U)*(1-X-2*U)*(1-X-U*W)
def J(P,n):return Q.from_dict({k[:-1]+(k[-1]+n,):v/math.prod(range(k[-1]+1,k[-1]+n+1))for k,v in P.to_dict().items()})
def intx(P):
    ans={}
    for(*k,j),v in P.to_dict().items():k=tuple(k);ans[k+(0,)]=ans.get(k+(0,),0)+v/(j+1)
    return Q.from_dict(ans)
N=rational(intx(g*J((X-L)*f,2)))
R,r=divmod(16*Df(u*w)-w**3*(3*w*w-15*w+20)*Df(2*u),w-2);assert not r
BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)]).inv()
ell_r=[]
for j in range(1,6):
    q,r=divmod(u**(j-1)*(16*w**j-2**j*w**3*(3*w*w-15*w+20)),w*(w-2));assert not r;ell_r.append(q)
pi=[sum(int(BJ[i,j])*ell_r[j]for j in range(5))for i in range(5)]
p=2*t
piL=sum(a*l**(j+1)for j,a in enumerate(pi))
pi0=pi[0];pip=sum(a*p**(j+1)for j,a in enumerate(pi))
piDp=sum((j+1)*a*p**j for j,a in enumerate(pi))
dp=660*p**4-1320*p**3+900*p**2-240*p+20
C1,r=divmod(Df(p)*piL-pip*Df(l),l-p);assert not r
C1=prim(C1)
C2=((l-p)*pip-l*p*Df(p)*pi0)*piDp+l*p*pip*dp*pi0
C2,r=divmod(prim(C2),t);assert not r

# Recurrence for a supported nonzero reflected d on the first pair.
# eta=d^T B_J, eta_j=x X_j + mu Y_j, where the Y_j use the fresh row.
SC=flint.fmpq_mpoly_ctx.get(['t','r','l']);s,r,v=SC.gens()
xs=[2*v**(j-1)/(j+1) for j in range(1,6)]
ys=[sum((v**(j-k)*k*(2*s)**(k-1)for k in range(2,j+1)),SC.constant(0))/(j+1)for j in range(1,6)]
qv=[2-40*v,360*v,-1200*v,1650*v,-792*v]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
# Coefficients in the anchored basis of (X-lambda)X^2(X-2t)^2.
ff=[SC.constant(0),-4*s*s*v,4*s*s+4*s*v,-4*s-v,SC.constant(1)]
minor=dot(xs,qv)*dot(ys,ff)-(dot(ys,qv)-(1-r))*dot(xs,ff)
ds=minor.to_dict();d=math.lcm(*(int(v.q)for v in ds.values()))
coef={k:int(v.p)*(d//int(v.q))for k,v in ds.items()}
gcd=math.gcd(*coef.values())
assert set(j for i,j,k in coef)=={0,1}
P01,P_r=[C.from_dict({(i,0,0,k):v//gcd for(i,j,k),v in coef.items()if j==a})for a in (0,1)]
assert P_r in (-l*l*((l-3*t)**2+t*t),l*l*((l-3*t)**2+t*t))
M=prim(P01*pi0+P_r*piDp)
assert N.degrees()==(2,3,1,1) and C1.degrees()==(4,4,3,4)
assert C2.degrees()==(9,8,6,1) and M.degrees()==(6,4,3,4)

ZW=[]; W=[]
for zz in (C1,C2,M):
    h=prim(zz.resultant(N,'l'))
    if zz==M:
        h,r=divmod(h,t);assert not r
    ZW.append(h)
    W.append(prim(h.resultant(R,'w')))
assert [v.degrees()for v in ZW]==[(12,16,7,0),(11,11,7,0),(13,16,7,0)]
assert [v.degrees()for v in W]==[(48,76,0,0),(44,54,0,0),(52,76,0,0)]
print('exact fresh-end tail and first-pair recurrence: bivariate projections (48,76),(44,54),(52,76)')

p=31
MC=flint.nmod_mpoly_ctx.get(['t','u'],p)
BM=[MC.from_dict({k[:2]:int(v)%p for k,v in Q.to_dict().items()})for Q in W]
assert [q.degrees()for q in BM]==[(48,76),(44,54),(52,76)]
def project(i,j,el):
    S=BM[i].resultant(BM[j],'tu'[el])
    assert S.degrees()[el]==0
    h=S.to_dict()
    return flint.nmod_poly([int(h.get((k,0)if el==1 else (0,k),0))
                           for k in range(S.degrees()[1-el]+1)],p)
T01=project(0,1,1)
U01=project(0,1,0)
cap=48*54+44*76
assert cap==5936 and T01.degree()==U01.degree()==cap
print('integer t and u resultants: degree cap 5936 attained both ways modulo 31')
T02,T12=project(0,2,1),project(1,2,1)
assert (T02.degree(),T12.degree())==(7600,6137)
T=T01.gcd(T02).gcd(T12)
assert T.degree()==224
def checked_factors(g,p=None):
    unit,fac=g.factor()
    h=1
    for f,e in fac:
        if p is None:assert f.is_irreducible()
        else:irred_check(f,p)
        h*=f**e
    assert h*unit==g
    return fac

def polspec(P,fc,var,vals,degs=None):
    pc=flint.fq_default_poly_ctx(fc)
    raw=P.to_dict()
    if degs is None:ds=P.degrees()
    else:ds=degs
    jmax=max(0,ds[var]);cs=[fc(0)for _ in range(jmax+1)]
    for m,b in raw.items():
        cb=fc(int(b))
        for i,s in vals.items():
            if s is None:
                if m[i]!=ds[i]:cb=fc(0);break
            elif m[i]:cb*=s**int(m[i])
        cs[m[var]]+=cb
    return pc(cs)
def roots_common(c,pols,dgs,pr):
    assert dgs is None or len(pols)==len(dgs)
    gd=None
    if dgs is not None and all(F.degree()<d for F,d in zip(pols,dgs)):
        yield c,None,(lambda x:x)
    for F in pols:
        if F:
            gd=F if gd is None else F.gcd(gd)
            if gd.degree()==0:return
    if gd is None: raise RuntimeError('Infinite affine fiber')
    d=c.degree()
    for q,e in checked_factors(gd):
        if q.degree()==1:
            yield c,-q[0]/q[1],(lambda x:x)
        else:
            ext=flint.fq_default_ctx(p=pr,degree=d*q.degree())
            xp=flint.fq_default_poly_ctx(ext)
            cq=xp([ext(int(j))for j in c.modulus()])
            q0=checked_factors(cq)[0][0];assert q0.degree()==1
            a=-q0[0]/q0[1]
            def cast(x,ext=ext,a=a):
                if x is None:return None
                y=ext(0)
                for j in reversed(x.polynomial().coeffs()):y=y*a+ext(int(j))
                return y
            qq=xp([cast(h)for h in q.coeffs()])
            qq0=checked_factors(qq)[0][0];assert qq0.degree()==1
            v=-qq0[0]/qq0[1];assert cq(a).is_zero() and qq(v).is_zero()
            yield ext,v,cast
def facroots(A,p):
    for f,e in checked_factors(A,p):
        if f.degree()==1:
            fc=flint.fq_default_ctx(p=p,degree=1)
            yield fc,fc(-int(f[0])*pow(int(f[1]),-1,p)),int(f.degree())
        else:
            fc=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(aslist(f)))
            u=fc.gen();assert sum((fc(int(j))*u**i for i,j in enumerate(f.coeffs())),fc(0)).is_zero()
            yield fc,u,int(f.degree())


assert sorted((q.degree(),e)for q,e in checked_factors(T,p))==[(1,4),(2,4),(4,4),(4,4),(45,4)]
print('mod 31 common univariate t-gcd has degree 224, factor degrees 1,2,4,4,45 each to the fourth power')
tn=un=wn=ln=winf=linf=0
for ct,tt,_ in facroots(T,p):
    tn+=1
    up=[polspec(Q,ct,1,{0:tt})for Q in W]
    assert any(up),'positive-dimensional affine u fiber'
    for cu,uu,castu in roots_common(ct,up,None,p):
        un+=1
        tu=castu(tt)
        wg=[R]+ZW
        wp=[polspec(Q,cu,2,{0:tu,1:uu})for Q in wg]
        wd=[Q.degrees()[2]for Q in wg]
        for cw,ww,castw in roots_common(cu,wp,wd,p):
            wn+=1
            if ww is None:winf+=1
            t0,u0=map(castw,(tu,uu))
            lg=[N,C1,C2,M]
            lp=[polspec(Q,cw,3,{0:t0,1:u0,2:ww})for Q in lg]
            ld=[Q.degrees()[3]for Q in lg]
            for cl,ll,castl in roots_common(cw,lp,ld,p):
                ln+=1
                if ll is None:linf+=1
assert (tn,un,wn,ln,winf,linf)==(5,5,5,0,0,0)
print('algebraic-closure residue orbits: t,u,w,lambda = 5,5,5,0; projected infinity w,lambda = 0,0')
print('the rank-three fresh-end first-pair, opposite-repeat, zero-tap chart is impossible')
