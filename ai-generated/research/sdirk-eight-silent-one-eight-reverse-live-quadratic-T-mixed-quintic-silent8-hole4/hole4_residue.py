from hole4_model import *
from residue_tools import mod,factors
from flint import nmod_mpoly_ctx,nmod_poly,fmpz
from collections import defaultdict

def Cub_p(M,p,tt,uu):
    a=[0]*4
    for (k,j,i,l,m,n),q in M.Cub.to_dict().items():
        assert not (l or m or n)
        a[k]=(a[k]+mod(q,p)*pow(tt,j,p)*pow(uu,i,p))%p
    return nmod_poly(a,p)

def spec(A,C,p,s0,t0,u0):
    pwr=lambda x,k:pow(x,k,p)
    d=defaultdict(int)
    for (a,b,c,j,k,l),v in A.to_dict().items():
        d[k,j,l]=(d[k,j,l]+mod(v,p)*pwr(s0,a)*pwr(t0,b)*pwr(u0,c))%p
    return C.from_dict(d)

def uni(A,p):
    assert A.degrees()[0]==A.degrees()[2]==0
    K=A.to_dict()
    return nmod_poly([int(K.get((0,k,0),0)) for k in range(A.degrees()[1]+1)],p)
def split_h(A,p,s0,t0,u0):
    C=nmod_mpoly_ctx.get(('eta','g','X'),p)
    return uni(spec(A,C,p,s0,t0,u0),p)

def cap(A,B):
    m,n=A.degrees()[4],B.degrees()[4]
    w=lambda P,e:max(j-e*k for _,_,_,j,k,l in P.to_dict())
    return min((n*w(A,a)+m*w(B,a)+a*m*n,a,w(A,a),w(B,a)) for a in range(-12,13))

def projection(front,p,ss,tt,uu):
    M,(H,W),geo,guards=setup(front)
    C=nmod_mpoly_ctx.get(('eta','g','X'),p)
    A,B=[spec(v,C,p,ss,tt,uu) for v in (H,W)]
    assert A.degrees()[0]==2 and B.degrees()[0]==4
    return uni(A.resultant(B,0),p),cap(H,W)
