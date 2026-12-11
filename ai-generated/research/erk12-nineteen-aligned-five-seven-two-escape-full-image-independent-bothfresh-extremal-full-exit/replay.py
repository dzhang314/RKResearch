from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys,runpy,math,itertools,flint
base=Path(__file__).resolve().parent.parent
prefix="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"
sys.path.insert(0,str(base/(prefix+"zero-pool-both-repeat-no-cross-exit")))
from gates import Df, aslist, m2u, irred_check
with redirect_stdout(StringIO()):
    E=runpy.run_path(str(base/(prefix+"bothfresh-extremal-equal-half-exit")/"replay.py"))
L,F,G,A,A0,Bi,y=(E[k]for k in ("L","F","G","A","A0","Bi","y"))
p=19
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

CC=flint.nmod_mpoly_ctx.get(['t','u','a','b','c','d'],p);T,U,Aa,Bb,Cc,Dd=CC.gens()
R=flint.nmod_mpoly_ctx.get(['t','u'],p)
def transfer(Q,k):
    return CC.from_dict({(i,j,a if k==0 else 0,b if k<=1 else 0,a if k>=1 else 0,b if k>=2 else 0):int(v)%p
                         for(i,j,a,b),v in Q.to_dict().items()})
M=[[transfer(Q,i)for Q in (L,F,G)]for i in range(3)]
det=sum((-1)**sum(v[i]>v[j]for i in range(3)for j in range(i+1,3))*math.prod(M[i][j]for i,j in enumerate(v))for v in itertools.permutations(range(3)))
P,rem=divmod(det,(Aa-Cc)*(Bb-Dd));assert not rem
rows=[(i,j)for i in range(3)for j in range(6)]
cols=[(i,j)for i in range(6)for j in range(3)]
data=[[{}for j in cols]for i in rows]
for(i,j,a,b,c,d),v in P.to_dict().items():data[rows.index((a,b))][cols.index((c,d))][i,j]=int(v)
S=[[R.from_dict(q)for q in row]for row in data]
def det_bare(A):
    A=[r[:]for r in A];prev=R.constant(1);n=len(A);sig=1
    for k in range(n-1):
        pk=next((j for j in range(k,n)if A[j][k]),None)
        if pk is None:return R.constant(0)
        if pk!=k:A[k],A[pk]=A[pk],A[k];sig=-sig
        d=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                h,rr=divmod(d*A[i][j]-A[i][k]*A[k][j],prev)
                assert not rr
                A[i][j]=h
            A[i][k]=R.constant(0)
        prev=d
    return sig*A[-1][-1]

assert P.degrees()==(10,10,2,5,5,2)
D=det_bare(S)
assert D.degrees()==(117,117)
DD=next(h for h,e in D.factor()[1]if h.degrees()==(84,84) and e==1)
x=flint.nmod_poly([0,1],p)
vert=[x*x+6*x+14,x**3+6*x*x+6*x+9,x**3+6*x*x+17*x+2,x**4+9*x**3+10*x*x+2*x+10]
t,u=R.gens()
J=t**9*u**9*DD
for h in vert:
    irred_check(h,p)
    for X0 in (t,u):J*=sum(int(v)*X0**i for i,v in enumerate(h.coeffs()))**2
v,rem=divmod(D,J)
assert not rem and v and v.degrees()==(0,0)
print("mod 19 cross Dixon matrix 18x18: bidegree (117,117), one (84,84) factor and eight non-monomial axis factors")
def coeffs(fc,row):
    ctx=flint.fq_default_poly_ctx(fc)
    # polynomial in b with coefficients represented by polynomials in u
    out=[]
    ds=y
    for k in range(4):
        a=[fc(0)]*5
        for j in range(5):
            for(i,l,m,n),v in ds[j].to_dict().items():
                if n==k:a[l]+=fc(int(v))*row[j]
        out.append(ctx(a))
    return out
def result(f,g,m,n,fc):
    df,dg=m-f.degree(),n-g.degree()
    if not f or not g or df and dg:return fc(0)
    s=fc(1)
    if df:s*=(-1)**(n*df)*g[n]**df
    if dg:s*=f[m]**dg
    while g.degree()>0:
        r=f%g
        if not r:return fc(0)
        s*=(-1)**(f.degree()*g.degree())*g[g.degree()]**(f.degree()-r.degree())
        f,g=g,r
    return s*g[0]**f.degree()
def proj(A,B,fc):
    pc=flint.fq_default_poly_ctx(fc);x=pc.gen()
    m,n=len(A)-1,len(B)-1
    d0=max(q.degree()for q in A);d1=max(q.degree()for q in B);N=m*d1+n*d0
    assert fc.degree()>1 or N<p
    g=fc.gen()if fc.degree()>1 else fc(0)
    nodes=[fc(i%p)+fc(i//p)*g for i in range(N+1)]
    vals=[result(pc([q(v)for q in A]),pc([q(v)for q in B]),m,n,fc)for v in nodes]
    value=pc([0]);H=pc([1])
    for u,v in zip(nodes,vals):
        value+=((v-value(u))/H(u))*H
        H*=x-u
    assert all(value(u)==v for u,v in zip(nodes,vals))
    return value
def field_coeff(X,fc):
    pc=flint.fq_default_poly_ctx(fc)
    return [pc([fc(int(X.to_dict().get((i,j),0)))for i in range(X.degrees()[0]+1)])for j in range(X.degrees()[1]+1)]
def no_right(t0,a0,fc):
    pc=flint.fq_default_poly_ctx(fc)
    e1=a0*a0
    eta=[6*(a0-1)*(e1-2*a0-2),4*a0*(3*e1-10*a0+2)*t0,12*e1*(2*a0-7)*t0*t0,48*e1*(a0-4)*t0**3,80*e1*(a0-5)*t0**4]
    v=[sum(fc(int(Bi[i,j]))*eta[j]for j in range(5))for i in range(5)]
    w=[sum(fc(int(Bi[i,j]))*(j+2)*eta[j]for j in range(5))for i in range(5)]
    F0,F1,F2=[coeffs(fc,r)for r in (v,w,[(j+2)*v[j]for j in range(5)])]
    A=field_coeff(AA,fc)
    R=[proj(Q,H,fc)for Q,H in itertools.combinations([F0,F1,F2,A],2)]
    G=R[0]
    for q in R[1:]:G=G.gcd(q)
    assert G
    assert all(v.is_zero()for v in G.coeffs()[:-1])
    return fc.degree()

MC=flint.nmod_mpoly_ctx.get(['u','b'],p);U,B=MC.gens()
AA=MC.from_dict({k:int(v)%p for k,v in A0.to_dict().items()})
track=[]
for h in vert:
    for c,t0,dd in facroots(h,p):
        f0=polspec(AA,c,1,{0:t0})
        assert f0
        seen=[]
        for fc,a0,cast in roots_common(c,[f0],None,p):
            if a0:seen.append(no_right(cast(t0),a0,fc))
        track.append((dd,sorted(seen)))
assert track==[(2,[2,4,14]),(3,[3,27]),(3,[3,9,18]),(4,[4,8,28])]
print("four vertical t factor orbits and their reflected u factors fail all original finite residue gates")
OT=flint.nmod_mpoly_ctx.get(['t','u','a','b'],19)
def cv(X):return OT.from_dict({k:int(v)%19 for k,v in X.to_dict().items()})
H0=cv(L).resultant(cv(F),'b')
def monstrip(Q):
    ms=[min(k[i]for k in Q.to_dict())for i in range(4)]
    return OT.from_dict({tuple(k[i]-ms[i]for i in range(4)):int(v)for k,v in Q.to_dict().items()}),ms
H0,sup=monstrip(H0);assert sup==[0,3,3,0]
H=H0.resultant(cv(A),'a')
H=R.from_dict({k[:2]:int(v)for k,v in H.to_dict().items()})
HH=R.from_dict({(j,i):int(v)for(i,j),v in H.to_dict().items()})
assert H.degrees()==(240,120) and HH.degrees()==(120,240)
p=19
x=flint.nmod_poly([0,1],p)
def polys(F):
    t,u=F.degrees()
    labs=[[0]*(t+1)for j in range(u+1)]
    for(i,j),v in F.to_dict().items():labs[j][i]=int(v)
    return [flint.nmod_poly(q,p)for q in labs]
def crt(arr):
    while len(arr)>1:
        ns=[]
        for i in range(0,len(arr),2):
            if i+1==len(arr):ns.append(arr[i]);break
            p0,s=arr[i];p1,t=arr[i+1]
            G,a,b=p0.xgcd(p1);assert G==1
            v=s+p0*(((t-s)*a)%p1)
            ns.append((p0*p1,v))
        arr=ns
    return arr[0][1]
fl,gl,hl=map(polys,(DD,H,HH))
r,n,m=[len(q)-1 for q in (fl,gl,hl)]
cap0=DD.degrees()[0]*n+H.degrees()[0]*r
cap1=DD.degrees()[0]*m+HH.degrees()[0]*r
caps=[cap0,cap1];N=(max(caps)//4)+1
assert caps==[30240,30240] and N==7561
mods=[];data0=[];data1=[]
pcmod=flint.fmpz_mod_poly_ctx(p)
for j in range(p**4):
    c=j%p
    if c==0:continue
    coeff=[c,(j//p)%p,(j//p**2)%p,j//p**3,1]
    h=flint.nmod_poly(coeff,p)
    if x.pow_mod(p**4,h)!=x or (x.pow_mod(p*p,h)-x).gcd(h).degree()!=0:continue
    mods.append(h)
    fc=flint.fq_default_ctx(modulus=pcmod(coeff),check_modulus=False)
    pc=flint.fq_default_poly_ctx(fc)
    d0=pc([fc(q%h)for q in fl]);g0=pc([fc(q%h)for q in gl]);g1=pc([fc(q%h)for q in hl])
    res0=result(d0,g0,r,n,fc)
    res1=result(d0,g1,r,m,fc)
    data0.append((h,flint.nmod_poly([int(v)for v in res0.polynomial().coeffs()],p)))
    data1.append((h,flint.nmod_poly([int(v)for v in res1.polynomial().coeffs()],p)))
    if len(mods)==N:break
assert len(mods)==N
Q0,Q1=crt(data0),crt(data1)
assert Q0.degree()==30060 and Q1.degree()==30240
assert all(Q0%h==r for h,r in data0) and all(Q1%h==r for h,r in data1)
Z=Q0.gcd(Q1)

assert Z==x+5
print("7561 exact quartic CRT samples, verified at every factor: resultant degrees 30060 and 30240; gcd t+5")
p19=19
UT=m2u(A0,p19,1,{0:14})
assert UT.degree()==9 and sorted((q.degree(),e)for q,e in checked_factors(UT,p19))==[(1,1),(8,1)]
for fc,a0,dd in facroots(UT,p19):
    for Q in (L,F,G):assert Q is not None
    pc=flint.fq_default_poly_ctx(fc)
    g=pc([fc(int(v))for v in UT.coeffs()])
    Bs=[polspec(Q,fc,3,{0:fc(14),1:fc(14),2:a0})for Q in (L,F,G)]
    for q in Bs:g=g.gcd(q)
    assert g.degree()==0
print("only t=u=14 remains in residue; both finite a-orbits have original b gcd one")
print("no both-fresh both-extremal pair candidate can lift from the 19-adic unit torus")
