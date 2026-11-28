"""Projection fibers retain rank-loss and all signed geometric rows."""
from exact_j0 import *
from collections import defaultdict
from residue_tools import factors,mod
from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz,fmpq_poly

def sp(F,C,p,t0,u0,s0):
    a=defaultdict(int)
    for (i,j,k,l,m),v in F.to_dict().items():
        a[l,k]=(a[l,k]+mod(v,p)*pow(t0,i,p)*pow(u0,j,p)*pow(s0,m,p))%p
    return C.from_dict(a)
def roots(p,t):
    J,*_=arithmetic_extra()
    D=[0]*4
    for (i,j,k,l,m),v in J.to_dict().items():
        assert not(j or k or l)
        D[m]=(D[m]+mod(v,p)*pow(t,i,p))%p
    return [int(s) for s,e in nmod_poly(D,p).roots() if e==1]
def uni(F,p):
    assert F.degrees()[0]==0
    return nmod_poly([int(F.to_dict().get((0,k),0)) for k in range(F.degrees()[1]+1)],p)

def local(p,t0,u0,s0):
    J,M,D,geo=parents()
    A,B,y,a,b,q,qq,c,x,hs=geo
    N=nmod_mpoly_ctx.get(('z','g'),p)
    spec=lambda F:sp(F,N,p,t0,u0,s0)
    ds=[spec(a) for a in D]
    assert [a.degrees() for a in ds]==[(3,20),(2,19),(2,19)]
    Ex=ds[0].resultant(ds[1],0)
    F,U,(d1,d2,dg)=exact()
    assert all(d%p for d in (d1,d2,dg))
    X,Z=uni(spec(F),p),uni(spec(U),p)
    assert X==uni(Ex,p)*((d1*d1*d2**3)%p)
    assert X.degree()==85 and Z.degree()==72
    assert Z.gcd(uni(ds[0].resultant(ds[2],0),p)).degree()==Z.degree()
    cols=[[spec(a) for a in r0] for r0 in M]
    def det(A,B,C):
        return sum(((A[j]*B[k]-A[k]*B[j])*C[i] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))), A[0]*0)
    Gds=factors(Z)
    out=[]
    for f,e in Gds:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K);G=K.gen()
        def read(F):
            a=[K(0)]*(F.degrees()[0]+1)
            for (i,j),v in F.to_dict().items():a[i]+=K(int(v))*G**j
            return P(a)
        X=[[read(v) for v in row] for row in cols]
        hs=[read(spec(v)) for v in D]
        pd=[z.degree() for z in hs]
        raw=[det(*[X[i] for i in ids]) for ids in combinations(range(len(X)),3)]
        h0=P(0)
        for w in (*hs,*raw):
            h0=h0.gcd(w)
            if h0==1:break
        guards=[read(spec(v))[0]!=0 for v in (g,x-a,x-b,c-a,c-b,x-q,c-q,geo[-1])]
        out.append((f.degree(),e,pd,h0.degree(),guards))
        assert pd==[3,2,2] and h0==1 and all(guards)
    print(p,t0,u0,s0,'gamma factors after exact-size primary plus companion',out,flush=True)
    return out
if __name__=='__main__':
    now=monotonic()
    p=1031;u=316; q2=fmpq_poly([-1,0,2]);q3=fmpq_poly([2,-1,-4,1])
    assert q2.factor()[1]==[(q2,1)] and q3.factor()[1]==[(q3,1)]
    assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
    count=0
    for t,rs in ((279,[246,475,961]),(752,[185,560,682])):
        assert (2*t*t-1)%p==0 and 4*t%p!=0
        assert sorted(roots(p,t))==rs
        for ss in rs:count+=len(local(p,t,u,ss))
    assert count==50
    print('all arithmetic J=0 physical ratio fibers excluded',count,'elapsed',monotonic()-now,flush=True)
