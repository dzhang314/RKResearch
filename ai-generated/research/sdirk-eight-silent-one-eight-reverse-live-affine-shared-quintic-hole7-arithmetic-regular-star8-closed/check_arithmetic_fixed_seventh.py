"""Actual ordinary arithmetic eighth u=1,2 in regular arithmetic actual hole seven."""
import check_primitive_tails
from first5_model import at,C,ev,g,model,one,red,zero,Kcoeff,r
from first5_projection import project,mod2
from flint import nmod_poly,nmod_mpoly_ctx
from time import monotonic

def check():
    # The audited primitive at u=2 gives xi=1 (terminal collision);
    # at u=1 it gives xi=0 or 2, and xi=2 is the penultimate collision.
    # Thus the sole noncollision is u=1,r=1. Its paid rear has the
    # following exact denominator-free polynomial.
    s,_,_=project()
    _,_,(DL,na,nb,D,Lr,Hr,J,RA,RT)=model()
    coeffs=[red(a*na+b*nb) for a,b in zip((1,-20,90,-140,70),Kcoeff(r)+[zero])]
    x,c,d=1-g,1-2*g,1-3*g
    S=at(s,1,one)
    F=at(2*ev(coeffs,d)-6*ev(coeffs,c)+6*ev(coeffs,x),1,one)
    assert [z.degrees()[1:] for z in (S,F)]==[(0,59,0,0),(0,7,0,0)]
    p,t=1009,285
    assert (2*t*t-1)%p==0 and (4*t)%p!=0
    X=nmod_mpoly_ctx.get(('r','gamma','s','y'),p,ordering='lex')
    def mp(z):
        z=mod2(z,p,t,X)
        assert all(i==k==l==0 for i,j,k,l in z.to_dict())
        return nmod_poly([int(z.to_dict().get((0,j,0,0),0)) for j in range(z.degrees()[1]+1)],p)
    A,B=map(mp,(S,F))
    assert [z.degree() for z in (A,B)]==[59,7] and A.gcd(B)==1
    print('u=2 terminal and u=1 penultimate collisions retained; u=1,r=1 full exact/reduced degrees 59/7, gcd one at 1009.',flush=True)

if __name__=='__main__':
    t=monotonic()
    check()
    print(f'Regular arithmetic ordinary eighth fixed gaps 1 and 2 excluded ({monotonic()-t:.3f}s).')
