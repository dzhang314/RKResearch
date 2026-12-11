import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math,itertools
from gates import Df,aslist,irred_check
C=flint.fmpz_mpoly_ctx.get(['t','z','u','l']);t,z,u,l=C.gens();I=C.constant
Q=flint.fmpq_mpoly_ctx.get(['t','z','u','l','X']);T,Z,U,L,X=Q.gens()
def prim(P):
    if not P:return P
    return P//math.gcd(*map(int,P.to_dict().values()))
def intpol(P):
    ds=P.to_dict();d=math.lcm(*(int(v.q)for v in ds.values()))
    assert all(k[-1]==0 for k in ds)
    return prim(C.from_dict({k[:-1]:int(v.p)*(d//int(v.q))for k,v in ds.items()}))
def co(P,j):return Q.from_dict({k[:-1]+(0,):a for k,a in P.to_dict().items()if k[-1]==j})
def J(P,n):return Q.from_dict({k[:-1]+(k[-1]+n,):v/math.prod(range(k[-1]+1,k[-1]+n+1))for k,v in P.to_dict().items()})
def it(P):
    ds={}
    for k,v in P.to_dict().items():q=k[:-1]+(0,);ds[q]=ds.get(q,0)+v/(k[-1]+1)
    return Q.from_dict(ds)
def det(a):
    n=len(a);return sum((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*math.prod(a[i][j]for i,j in enumerate(p))for p in itertools.permutations(range(n)))
f=X*(X-T)*(X-2*T)*(X-T*Z);g=(1-X)**2*(1-X-2*U)**2
h=(X-L)*f
N=intpol(it(g*J(h,2)))
# The same shifted repeat support at sites 2,3 gives the first two recurrence equations.
ell=[]
for j in range(1,6):
    a,b=divmod(T**(j-1)*(16*Z**j-2**j*Z**3*(3*Z*Z-15*Z+20)),Z*(Z-2));assert not b;ell.append(a)
xs=[2*L**(j-1)/(j+1)for j in range(1,6)]
ys=[sum((L**(j-k)*ell[k-1]for k in range(2,j+1)),Q.constant(0))/(j+1)for j in range(1,6)]
qq=[2-40*L,360*L,-1200*L,1650*L,-792*L]
dot=lambda a,b:sum(v*w for v,w in zip(a,b))
M=intpol(dot(xs,qq)*dot(ys,[co(h,j)for j in range(1,6)])-(dot(ys,qq)-ell[0])*dot(xs,[co(h,j)for j in range(1,6)]))
R,r=divmod(16*Df(t*z)-z**3*(3*z*z-15*z+20)*Df(2*t),z-2);assert not r
# Reflected fresh pair uses h itself as its true disjoint supported model.
# Its row on reflected B_J has coefficients eta_j=integral h*Y^j/(j+1).
eta=[it(h*(1-X)**(j+1))/(j+1)for j in range(1,6)]
assert all(eta[j-1]==sum(co(h,i)*flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))
                         for i in range(1,6))for j in range(1,6))
rows=[[(j+1)*eta[j-1],j*eta[j-2],j*(2*U)**(j-1)]for j in range(2,6)]
P=[]
for rr in itertools.combinations(range(4),3):
    a=intpol(det([rows[i]for i in rr]))
    b,r=divmod(a,u**(min(rr)+1));assert not r
    P.append(prim(b))
assert N.degrees()==(3,1,2,1) and M.degrees()==(7,4,0,4)
assert [b.degrees()for b in P]==[(6,2,2,2),(6,2,3,2),(6,2,3,2),(6,2,2,2)]
F=[]
for Q0 in [M]+P:
    q=prim(Q0.resultant(N,'l'))
    F.append(q)
W=[]
for Q0 in F:
    q=prim(Q0.resultant(R,'z'))
    W.append(q)

assert [q.degrees()for q in F]==[(19,8,8,0),(12,4,6,0),(12,4,7,0),(12,4,7,0),(12,4,6,0)]
assert [q.degrees()for q in W]==[(90,0,32,0),(56,0,24,0),(56,0,28,0),(56,0,28,0),(56,0,24,0)]
print('shifted repeat: exact lambda-then-z bivariate projections (90,32),(56,24),(56,28),(56,28),(56,24)')
def prepare(p):
    assert all(p%d for d in range(2,math.isqrt(p)+1))
    MM=flint.nmod_mpoly_ctx.get(['t','u'],p)
    forms=[MM.from_dict({(k[0],k[2]):int(v)%p for k,v in W0.to_dict().items()})for W0 in W]
    p0=p-1;primes=[];j=2
    while j*j<=p0:
        if p0%j==0:
            primes.append(j)
            while p0%j==0:p0//=j
        j+=1
    if p0>1:primes.append(p0)
    root=next(g for g in range(2,p)if all(pow(g,(p-1)//j,p)!=1 for j in primes))
    def coeffs(P,el):
        m,n=P.degrees()[el],P.degrees()[1-el]
        data=[[0]*(n+1)for _ in range(m+1)]
        for key,v in P.to_dict().items():data[key[el]][key[1-el]]=int(v)
        return [flint.nmod_poly(arr,p)for arr in data]
    def inverse_ntt(a,g):
        n=len(a)
        j=0
        for i in range(1,n):
            bit=n>>1
            while j&bit:j^=bit;bit>>=1
            j^=bit
            if i<j:a[i],a[j]=a[j],a[i]
        k=2
        while k<=n:
            w=pow(g,n//k,p)
            for i in range(0,n,k):
                r=1
                for j in range(i,i+k//2):
                    x,y=a[j],a[j+k//2]*r%p
                    a[j]=(x+y)%p;a[j+k//2]=(x-y)%p
                    r=r*w%p
            k*=2
        d=pow(n,-1,p);return [x*d%p for x in a]
    def r(i,j,el):
        A,B=forms[i],forms[j]
        m,n=A.degrees()[el],B.degrees()[el]
        cap=m*B.degrees()[1-el]+n*A.degrees()[1-el]
        sz=1<<int(cap).bit_length()
        assert (p-1)%sz==0
        r=pow(root,(p-1)//sz,p)
        assert pow(r,sz,p)==1 and pow(r,sz//2,p)!=1
        vc=1;vals=[];points=[]
        a,b=coeffs(A,el),coeffs(B,el)
        for j in range(sz):
            f=flint.nmod_poly([int(q(vc))for q in a],p)
            g=flint.nmod_poly([int(q(vc))for q in b],p)
            delta=m-f.degree();gamma=n-g.degree()
            if delta and gamma:s=0
            elif not f or not g:s=0
            else:
                s=int(f.resultant(g))
                if delta:s=s*pow(int(g[n]),delta,p)*(-1)**(n*delta)%p
                if gamma:s=s*pow(int(f[m]),gamma,p)%p
            vals.append(s);points.append(vc);vc=vc*r%p
        a=inverse_ntt(list(vals),pow(r,-1,p))
        assert not any(a[cap+1:])
        T=flint.nmod_poly(a,p)
        # Independently check all interpolation samples, not just a spot test.
        assert all(int(T(x))==v for x,v in zip(points,vals))
        return T
    return forms,r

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



pr=12289
w,r=prepare(pr)
assert [q.degrees()for q in w]==[(90,32),(56,24),(56,28),(56,28),(56,24)]
G0=r(1,4,1);G1=r(0,1,0)
assert G0.degree()==2688 and G1.degree()==3952
print('mod 12289 formal resultants: t and u degree caps 2688,3952 both attained')
G=G0
for i,j in [(1,2),(2,3),(0,1),(0,4)]:G=G.gcd(r(i,j,1))
assert G.degree()==224 and sorted((q.degree(),e)for q,e in checked_factors(G,pr))==[(6,4),(9,4),(20,4),(21,4)]
print('mod 12289 t common gcd degree224, exactly four irreducible orbits of degrees 6,9,20,21')
tn=un=zn=ln=zinf=linf=0
for ct,tt,_ in facroots(G,pr):
    tn+=1
    up=[polspec(P,ct,2,{0:tt})for P in W]
    assert any(up),'positive-dimensional affine u fiber'
    for cu,uu,castu in roots_common(ct,up,None,pr):
        un+=1
        tu=castu(tt)
        zzs=[R]+F
        zp=[polspec(Q,cu,1,{0:tu,2:uu})for Q in zzs]
        zd=[Q.degrees()[1]for Q in zzs]
        for cz,zz,castz in roots_common(cu,zp,zd,pr):
            zn+=1
            if zz is None:zinf+=1
            t0,u0=map(castz,(tu,uu))
            ls=[N,M]+P
            lp=[polspec(Q,cz,3,{0:t0,1:zz,2:u0})for Q in ls]
            ld=[Q.degrees()[3]for Q in ls]
            assert any(lp),'positive-dimensional affine lambda fiber'
            for _,ll,_ in roots_common(cz,lp,ld,pr):
                ln+=1
                if ll is None:linf+=1
assert (tn,un,zn,ln,zinf,linf)==(4,4,4,0,0,0)
print('complete projective residue orbits t,u,z,lambda = 4,4,4,0; infinite z,lambda = 0,0')
print('shifted repeated pair opposite an extremal fresh pair: impossible in the remaining rank-four chart')
