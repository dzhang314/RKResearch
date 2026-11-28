from quintic_model import *
from residue_tools import *
from flint import nmod_poly,fmpz
from collections import Counter

def U_poly(P,p,tt,uu):
    d=[0]*(P.degrees()[2]+1)
    for (i,j,k,l,m),v in P.to_dict().items():
        assert not (l or m)
        d[k]=(d[k]+mod(Q(v),p)*pow(tt,i,p)*pow(uu,j,p))%p
    return nmod_poly(d,p)
def placements(front,p,t0,u0):
    W0=truth(front)
    W,H,K,D,T,V,R=regular(front)
    Kg=at(K,4,g*s)
    G=U_poly(W0,p,t0,u0)
    assert G.degree()==23
    v=Counter()
    for f,e in factors(G):
        K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P0=fq_default_poly_ctx(K0);g0=K0.gen()
        get=lambda A:read(A,K0,P0,K0(t0),K0(u0),g0,K0(0),4)
        hh,kk=map(get,(H,Kg))
        assert hh.degree()==3 and kk.degree()==4
        assert hh.gcd(kk)==1
        v[f.degree(),e]+=1
    print(front,t0,'full gamma factors',[(p.degree(),m) for p,m in factors(G)],'actual s',v,flush=True)
    return v
if __name__=='__main__':
    start=monotonic()
    p,uu=1031,316
    assert fmpz(p).is_prime()
    assert P([-1,0,2]).factor()[1]==[(P([-1,0,2]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    assert (uu**3-4*uu*uu-uu+2)%p==0 and (3*uu*uu-8*uu-1)%p!=0
    for f in ('star','arithmetic'):
        for tt in (279,752):
            assert (2*tt*tt-1)%p==0 and 4*tt%p!=0
            ls=[1,1,10,11] if f=='star' else ([1,2,8,12] if tt==279 else [4,5,14])
            assert placements(f,p,tt,uu)==Counter((j,1) for j in ls)
    print(f'Quadratic T, pure L5, actual silent8 excluded, including shared roots ({monotonic()-start:.3f}s).')
