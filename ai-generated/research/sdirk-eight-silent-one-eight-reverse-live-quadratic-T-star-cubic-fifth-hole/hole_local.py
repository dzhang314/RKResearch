from fifth_hole import *
from residue_tools import mod,factors
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz,fmpq_poly

def uni(F,p,T,U,Y):
    a=[0]*(F.degrees()[2]+1)
    for (i,j,k,l,m),v in F.to_dict().items():
        assert not m
        a[k]=(a[k]+mod(v,p)*pow(T,i,p)*pow(U,j,p)*pow(Y,l,p))%p
    return nmod_poly(a,p)

def det(A,B,C):
    return sum(((A[i]*B[j]-A[j]*B[i])*C[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),A[0]*0)

def local(p,t0,u0,y):
    X,rows,(d2,d1)=model()
    N,L,M=[uni(v,p,t0,u0,y) for v in (X,d2,d1)]
    assert N.degree()==36 and N.gcd(L)==1
    ff=factors(N)
    print(p,t0,u0,y,'full gamma factors',[(f.degree(),e) for f,e in ff],flush=True)
    for f,e in ff:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K);A=K.gen()
        ev=lambda F:P([K(int(v)) for v in F.coeffs()])(A)
        s0=-K(y)-ev(M)/ev(L)
        def val(F,j):
            a=[K(0)]*(F.degrees()[3]+1 if j==3 else 1)
            for (k,l,m,n,r),v in F.to_dict().items():
                a[n if j==3 else 0]+=mod(v,p)*K(t0)**k*K(u0)**l*A**m*s0**r * (1 if j==3 else K(y)**n)
            return P(a)
        cols=[[val(v,3) for v in r] for r in fourth_row('star')]
        cols+= [[val(v,0) for v in r] for r in rows]
        dgs=[det(*[cols[i] for i in I]) for I in combinations(range(6),3)]
        H=P(0)
        for w in dgs:H=H.gcd(w)
        a,b=2+2*K(t0),2-2*K(t0)
        c,x=1-A-A*K(u0),1-A
        pegs=(A*a,A*b,A*s0,A*K(y),c,x)
        nonzero=bool(A!=0 and K(3)/4-K(9)/4*s0+K(9)/8*s0*s0-s0**3/8!=0 and
                     all(a!=b for i,a in enumerate(pegs) for b in pegs[i+1:]))
        assert H==1 and dgs[0].degree()==3 and nonzero
    return len(ff)

if __name__=='__main__':
    tt=monotonic()
    f2=fmpq_poly([-1,0,2]);f3=fmpq_poly([2,-1,-4,1])
    assert f2.factor()[1]==[(f2,1)] and f3.factor()[1]==[(f3,1)]
    p=193;u=88
    assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
    rr=(173,134,88)
    assert sorted((int(y),e) for y,e in nmod_poly([-6,18,-9,1],p).roots())==sorted((y,1) for y in rr)
    w=0
    for t in (167,26):
        assert (2*t*t-1)%p==0 and 4*t%p!=0
        for y in rr:w+=local(p,t,u,y)
    assert w==26
    print('Actual cubic fifth hole, all full gamma and shape fields excluded:',w,'elapsed',monotonic()-tt,flush=True)
