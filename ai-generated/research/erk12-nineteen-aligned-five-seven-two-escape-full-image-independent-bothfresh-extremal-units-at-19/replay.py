import sys,runpy,math,itertools,flint
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
prefix="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"
sys.path.insert(0,str(base/(prefix+"zero-pool-both-repeat-no-cross-exit")))
with redirect_stdout(StringIO()):
    data=runpy.run_path(str(base/(prefix+"bothfresh-extremal-equal-half-exit")/"replay.py"))
A0,Bi,y=(data[k]for k in ("A0","Bi","y"))
from gates import aslist,m2u,irred_check
IC=flint.fmpz_mpoly_ctx.get(['u','b']);U,B=IC.gens()
def mod2(P,p,ij=(1,3)):
    M=flint.nmod_mpoly_ctx.get(['u','b'],p)
    return M.from_dict({tuple(k[j]for j in ij):int(v)%p for k,v in P.to_dict().items()})
v=[sum(int(Bi[i,j])*y[j] for j in range(5))for i in range(5)]
w=[sum(int(Bi[i,j])*(j+2)*y[j] for j in range(5))for i in range(5)]
A2=IC.from_dict({(i,j):int(x)for(i,j),x in A0.to_dict().items()})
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

def chk(p):
    MC=flint.nmod_mpoly_ctx.get(['u','b'],p)
    U,B=MC.gens()
    A=mod2(A2,p,(0,1))
    assert A.degrees()==(10,10)
    def cc0(P):return m2u(P,p,1,{0:0})
    def uni(P):return m2u(P,p,0,{1:0})
    def Lb(P):
        m=P.degrees()[1];return uni(MC.from_dict({(i,0):int(v)for(i,j),v in P.to_dict().items()if j==m}))
    assert A.to_dict().get((10,10),0)
    if cc0(A).gcd(flint.nmod_poly([2,0,-3,1],p)).degree():
        print(p,'u0 baseline undesired',flush=True);return False
    supports=[[0],[3],[4],[0,4],[3,4]]
    for I in supports:
        for J in supports:
            if len(I)==len(J) and not int(flint.nmod_mat([[int(Bi[i,j])for j in J]for i in I],p).det()):
                print(p,'double pole minor bad',I,J,flush=True);return False
            if len(I)<len(J) and any(int(Bi[I[0],j])%p==0 for j in J):
                print(p,'double pole one bad',I,J,flush=True);return False
            if len(J)<len(I) and any(int(Bi[i,J[0]])%p==0 for i in I):
                print(p,'double pole one bad',I,J,flush=True);return False
    pols=[[mod2(v[i],p),mod2(w[i],p)] if len(I)==1 else [mod2(v[i],p)for i in I] for I in supports for i in [I[0]]]
    assert all(F.degrees()[1]==G.degrees()[1]==3 for F,G in pols)
    assert not (A.to_dict().get((0,0),0)==0 or any(v for (i,j),v in A.to_dict().items()if j==0 and i!=0))
    for I,(F,G) in zip(supports,pols):
        gh=Lb(A).gcd(Lb(F)).gcd(Lb(G))
        if gh.degree():print(p,'a-infty',I,gh.degree(),flush=True)
        Rs=[uni(P.resultant(Q,'b'))for P,Q in [(F,G),(F,A),(G,A)]]
        H=Rs[0].gcd(Rs[1]).gcd(Rs[2])
        sol=[]
        for c,uu,_ in facroots(H,p):
            Fs=[polspec(P,c,1,{0:uu})for P in (F,G,A)]
            if all(not E for E in Fs):sol.append('infinite fiber');continue
            for cb,bb,cast in roots_common(c,Fs,None,p):sol.append((cb.degree(),str(cast(uu)),str(bb)))
        print(p,I,'proj gcd',H.degree(),'sol',sol,flush=True)
        if sol or gh.degree()>0:return False
    return True


assert chk(19)
print('all half-scale pole supports fail at 19, including simultaneous poles')

p=19
MC=flint.nmod_mpoly_ctx.get(['u','b'],p);U,B=MC.gens()
AA=mod2(A2,p,(0,1))
C0=[6,12,24,48,80]
def att(P,j):
    return flint.nmod_poly([int(P.to_dict().get((i,j),0))for i in range(P.degrees()[0]+1)],p)
K=att(AA,10)
assert K.degree()==10 and sorted((r.degree(),e)for r,e in checked_factors(K,p))==[(1,1),(4,1),(5,1)]
def spec(P,fc,u0):
    return polspec(P,fc,1,{0:u0})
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
def resultant(f,g,m,n,fc):
    df, dg=m-f.degree(), n-g.degree()
    if not f or not g or df and dg:return fc(0)
    s=fc(1)
    if df:s*=(-1)**(df*n)*g[n]**df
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
    vals=[resultant(pc([q(v)for q in A]),pc([q(v)for q in B]),m,n,fc)for v in nodes]
    value=pc([0]);H=pc([1])
    for u,v in zip(nodes,vals):
        value+=((v-value(u))/H(u))*H
        H*=x-u
    assert all(value(u)==v for u,v in zip(nodes,vals))
    return value
for fc,t0,de in facroots(K,p):
    ob=[fc(k)*t0**i for i,k in enumerate(C0)]
    cf=[sum(ob[i]*fc(int(Bi[i,j]))for i in range(5))for j in range(5)]
    cg=[sum(ob[i]*fc((i+2)*int(Bi[i,j]))for i in range(5))for j in range(5)]
    ch=[(j+2)*cf[j]for j in range(5)]
    F0,F1,F2=[coeffs(fc,r)for r in (cf,cg,ch)]
    pc=flint.fq_default_poly_ctx(fc)
    Aa=[pc([fc(int(AA.to_dict().get((i,j),0)))for i in range(11)])for j in range(11)]
    inf=Aa[-1].gcd(F0[-1]).gcd(F1[-1]).gcd(F2[-1])
    assert inf.degree()==0
    print('normalized-clock pole orbit degree',de,': opposite infinite clock impossible',flush=True)
    if fc.degree()==1:
        # Native bivariate operation over the prime field for a rational pole root.
        def bv(P):return MC.from_dict({(i,j):int(q)for j,r in enumerate(P)for i,q in enumerate(r.coeffs())})
        R=[]
        for P,Q in itertools.combinations([F0,F1,F2,Aa],2):
            H=bv(P).resultant(bv(Q),'b')
            R.append(pc([fc(int(x))for x in m2u(H,p,0,{1:0}).coeffs()]))
    else:
        R=[proj(P,Q,fc)for P,Q in itertools.combinations([F0,F1,F2,Aa],2)]
    h=R[0]
    for q in R[1:]:h=h.gcd(q)
    assert h.degree()==0
    print('normalized-clock pole orbit degree',de,': opposite finite clock impossible',flush=True)
print('all four actual half-scale and normalized-clock parameters are valuation units at 19')
