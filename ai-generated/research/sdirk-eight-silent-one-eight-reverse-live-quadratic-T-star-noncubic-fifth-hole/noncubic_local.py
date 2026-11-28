"""All exact noncubic literal-fifth-hole gamma/s/ratio factors."""
from projection import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz,fmpq_poly
from itertools import combinations

def det(A,B,C):
    return sum(((A[i]*B[j]-A[j]*B[i])*C[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),A[0]*0)

def local(p,t0,u0):
    M,W,root=new()
    J,den=exact()
    C0=nmod_mpoly_ctx.get(('s','g'),p)
    rp=lambda X:mr(X,C0,p,t0,u0)
    A,B=rp(M),rp(W)
    assert A.degrees()==(6,4) and B.degrees()==(10,20)
    G=uni(rp(J),p)
    assert G.degree()==160 and all(d%p for d in den)
    assert G==uni(A.resultant(B,0),p)*((pow(den[0],10,p)*pow(den[1],6,p))%p)
    fs=factors(G)
    assert sorted((f.degree(),e) for f,e in fs)==[(3,1),(4,1),(11,1),(20,1),(122,1)]
    out=[]
    for f,e in fs:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='gamma')
        P=fq_default_poly_ctx(K);G=K.gen()
        def head(F):
            aa=[K(0)]*(F.degrees()[0]+1)
            for (i,j),v in F.to_dict().items():aa[i]+=K(int(v))*G**j
            return P(aa)
        M0,W0=head(A),head(B)
        assert M0.degree()==6 and W0.degree()==10
        S=M0.gcd(W0)
        assert S.degree()==1
        s0=-S[0]/S[1]
        y=(3*s0-1)/2
        a,b=2+2*K(t0),2-2*K(t0)
        c,x=1-G-G*K(u0),1-G
        pegs=(G*a,G*b,G*s0,G*y,c,x)
        hv=lambda q:(-q**3+9*q*q-18*q+6)/8
        assert G!=0 and hv(s0)!=0 and hv(y)!=0
        assert all(w!=z for i,w in enumerate(pegs) for z in pegs[i+1:])
        def val(F):
            a=[K(0)]*(F.degrees()[3]+1)
            for (i,j,k,r,s),v in F.to_dict().items():
                a[r]+=mod(v,p)*K(t0)**i*K(u0)**j*G**k*s0**s
            return P(a)
        cols=[[val(v) for v in e] for e in (*fourth_row('star'),*root)]
        dgs=[det(*[cols[i] for i in k]) for k in combinations(range(6),3)]
        assert dgs[0].degree()==3
        Z=P(0)
        for m in dgs:Z=Z.gcd(m)
        assert Z==1
        out.append((f.degree(),S.degree(),dgs[0].degree(),Z.degree()))
    print('noncubic ordinary fifth hole actual',p,t0,u0,'all gamma/s/ratio fields',out,flush=True)
    return out

if __name__=='__main__':
    tt=monotonic()
    p=1031;u=316
    f2=fmpq_poly([-1,0,2]);f3=fmpq_poly([2,-1,-4,1])
    assert f2.factor()[1]==[(f2,1)] and f3.factor()[1]==[(f3,1)]
    assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
    for t in (279,752):
        assert (2*t*t-1)%p==0 and 4*t%p!=0
        local(p,t,u)
    print('Full noncubic actual ordinary fifth hole excluded; elapsed',monotonic()-tt,flush=True)
