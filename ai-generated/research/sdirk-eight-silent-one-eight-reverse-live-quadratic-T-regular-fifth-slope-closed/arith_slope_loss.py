"""Both arithmetic fifth tap slopes: all exact s-cubic fibers."""
from fifth_graph import *
from residue_tools import mod,factors
from flint import fmpz,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly

@lru_cache(None)
def arith_total():
    (E,G,PA,PT,Q5,J,R),(A,B,m,ha,hb,H4,D,RA,RT,ellY,A1,B1)=geometry('arithmetic')
    tau=6+4*tt
    kap=rd(Q(729,56)-Q(129,7)*tt)
    assert rd(kap*invc(kap))==1
    assert R==rd(kap*(ss+yy-tau))
    assert rd(RT*E-RA*G)==rd(D*J)
    J0=Az(J,5,tau-ss)
    F=[Az(Z,5,tau-ss) for Z in (PA,PT,E,G)]
    assert J0.degrees()[4]==3 and all(Q0.degrees()[2]==4 for Q0 in F)
    print('arithmetic both-slope loss: exact s degree',J0.degrees()[4],
          'four gamma degrees',[Q0.degrees()[2] for Q0 in F],flush=True)
    return J0,F

def local(p,t0):
    J,F=arith_total()
    a=[0]*4
    for (i,j,k,r,s,y),q in J.to_dict().items():
        assert not (j or k or r or y)
        a[s]=(a[s]+mod(q,p)*pow(t0,i,p))%p
    N=nmod_poly(a,p)
    assert N.degree()==3
    ff=factors(N)
    assert sorted((f.degree(),e) for f,e in ff)==[(1,1)]*3
    for f,e in ff:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='s')
        P=fq_default_poly_ctx(K);S=K.gen()
        def spec(Q0):
            a=[K(0)]*5
            for (i,j,k,r,s,y),q in Q0.to_dict().items():
                assert not(j or r or y)
                a[k]+=mod(q,p)*K(t0)**i*S**s
            return P(a)
        fs=list(map(spec,F))
        D=fs[0].gcd(fs[1]).gcd(fs[2]).gcd(fs[3])
        print(p,t0,'full s factor',f.degree(),e,
              'gamma degrees',[Q0.degree() for Q0 in fs],'gcd',D,flush=True)
        assert all(Q0.degree()==4 for Q0 in fs)
        assert D==1

if __name__=='__main__':
    p=1031; assert fmpz(p).is_prime()
    for t0 in (279,752):
        assert (2*t0*t0-1)%p==0 and 4*t0%p!=0
        local(p,t0)
