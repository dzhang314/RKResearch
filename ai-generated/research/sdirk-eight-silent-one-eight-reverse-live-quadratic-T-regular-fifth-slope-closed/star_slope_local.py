"""Degree-12 star both-slope loss: actual γ fields and all ratio parents."""
from star_slope_loss import *
from four_linear import fourth_row
from residue_tools import mod,factors
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

def fmod(f,p):return nmod_poly([mod(a,p) for a in f.coeffs()],p)

def read0(A,K,P,p,t0,u0,G,s0):
    a=[K(0)]*(A.degrees()[3]+1)
    for (j,k,l,m,n),v in A.to_dict().items():
        a[m]+=mod(v,p)*K(t0)**j*K(u0)**k*G**l*s0**n
    return P(a)

def det(A,B,C):
    return sum(( (A[i]*B[j]-A[j]*B[i])*C[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))), A[0]*0)

def local(p,t0,u0):
    Gamma,Ns,Ds,*_=raw_loss()
    N,rem=divmod(Gamma,Ds)
    assert not rem and Gamma.degree()==16 and N.degree()==12 and N.gcd(Ds)==1
    n=fmod(N,p);ns=fmod(Ns,p);ds=fmod(Ds,p)
    assert n.degree()==12 and n.gcd(ds)==1
    M=fourth_row('star')
    ff=factors(n)
    assert sorted((f.degree(),e) for f,e in ff)==[(1,1),(1,1),(4,1),(6,1)]
    for f,e in ff:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K);G=K.gen()
        ev=lambda f:P([K(int(a)) for a in f.coeffs()])(G)
        s=ev(ns)/ev(ds);y=(3*s-1)/2
        c=1-G-G*K(u0);x=1-G
        A=2+2*K(t0);B=2-2*K(t0)
        h=K(3)/4-K(9)/4*s+K(9)/8*s*s-s**3/8
        roots=(G*A,G*B,G*s,c,x)
        assert G!=0 and h!=0 and s!=y and y!=A and y!=B
        assert all(a!=b for i,a in enumerate(roots) for b in roots[i+1:])
        Q=[[read0(Aa,K,P,p,t0,u0,G,s) for Aa in row] for row in M]
        dgs=[det(*[Q[i] for i in I]) for I in ((0,1,2),(0,1,3),(0,2,3),(1,2,3))]
        assert [v.degree() for v in dgs]==[3,4,4,4]
        gg=dgs[0].gcd(dgs[1]).gcd(dgs[2]).gcd(dgs[3])
        assert gg==1
        print('star fifth slope loss',p,t0,u0,'gamma degree/multiplicity',f.degree(),e,
              'ratio degrees',[v.degree() for v in dgs],'gcd',gg,flush=True)
    return True
if __name__=='__main__':
    for t0 in (279,752):local(1031,t0,316)
