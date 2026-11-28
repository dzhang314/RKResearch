"""Exact guarded star eighth norm via a low-degree physical fourth remainder."""
from star8_model import star8,strip
from regular_model import red,g,s,coeff
from check_regular_finite import divide,mod2
from flint import nmod_mpoly_ctx
from functools import lru_cache
from time import monotonic

def prem(A,Q):
    d=Q.degrees()[3]
    z=coeff(Q,3,d)
    for k in range(A.degrees()[3],d-1,-1):
        A=red(z*A-coeff(A,3,k)*Q*s**(k-d))
    assert A.degrees()[3]<=1
    return A

@lru_cache(None)
def projected_star8():
    Q,Xi,params,data,gs=star8()
    nA=gs[2]
    T,ex=strip(Xi,gs[:7]+(params[1],))
    assert Xi.degrees()==(1,27,50,12,0) and T.degrees()==(1,24,47,12,0)
    assert ex==(0,0,1,0,0,0,0,0)
    A=prem(T,Q)
    V,(j,k)=strip(A,(g,nA))
    assert A.degrees()==(1,57,124,1,0)
    assert (j,k)==(15,1) and V.degrees()==(1,54,106,1,0)
    a,b,c=[coeff(Q,3,i) for i in range(3)]
    d,e=[coeff(V,3,i) for i in range(2)]
    R=red(c*d*d-b*d*e+a*e*e)
    assert c==red(70*g**4*nA)
    assert 60-2*j>=0 and 12-2*k>=0
    S=divide(divide(R,g**(60-2*j)),red(nA**(12-2*k)))/70**11
    assert S.degrees()==(1,81,159,0,0)
    print("physical w determinant (r,g,s)=(24,47,12) after n_alpha;",
          "affine exact remainder",A.degrees(),(j,k),V.degrees(),flush=True)
    print("guarded star eighth S-projection bidegree (81,159)",flush=True)
    return Q,T,S

def check():
    r=monotonic()
    Q,T,S=projected_star8()
    p=1009
    C=nmod_mpoly_ctx.get(("r","gamma","s","y"),p)
    fld=lambda u:mod2(u,p,285,C)
    a,b,c=map(fld,(Q,T,S))
    assert a.degrees()[2]==2 and b.degrees()[2]==12
    assert c.degrees()==(81,159,0,0)
    nA=star8()[-1][2]
    assert a.resultant(b,2)==c*fld(red(g**16*nA))
    print("exact guarded star eighth projection matches independent direct reduced norm",
          round(monotonic()-r,2),"sec",flush=True)

if __name__=="__main__":check()
