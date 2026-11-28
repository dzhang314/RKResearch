"""True noncubic star-fifth and signed ordinal fourth/fifth gates."""
from star_model import *

def plinear(ha,hb,la,lb,A,B):
    return red(((B-s)*la*inv_constant(ha)+(s-A)*lb*inv_constant(hb))*inv_constant(red(B-A)))
def composed(A,X):
    return at(A,4,X)

@lru_cache(None)
def gates():
    Span,K,H,D,gs,fs=signed_fast('star')
    C0,X0,Vd,Delta,la,lb,a,b,x,c,k,R=gs
    A,B,ha,hb,H4=fs
    yy=red((3*s-1)/2)
    d0,d1,d2=[coeff(D,4,i) for i in range(3)]
    ell=plinear(ha,hb,la,lb,A,B)
    assert red(D*(s-A)*(s-B))==red(ev(L4,g*s)-ell*H4)
    U=red(composed(ell,yy)+Q(4,3)*D*(5-s))
    V=red(d1+d2*(s+yy))
    HH=red(composed(H,yy)-H)
    diff=quot_any(HH,red(yy-s))
    assert diff and diff.degrees()[3:]==(2,2)
    J=red(U*diff-C0*(g*yy-r)*V)
    KK=at(K,4,g*s)
    K5=at(K,4,g*yy)
    DK=quot_any(red(K5-KK),red(yy-s))
    assert DK and DK.degrees()[3:]==(4,3)
    dd=(C0,X0,Vd,Delta,la,lb,a,b,x,c,k,ell,R)
    print('full primitive source input: H,Q5,K(s),K(y),diff(K)',
          [q.degrees() for q in (H,J,KK,K5,DK)],flush=True)
    return (H,J,KK,K5,DK),(U,V,d0,d1,d2),dd,(Span,K,D,H4,yy)

def homog_sub(H,aa,bb):
    k0=H.degrees()[4]
    return red(sum(coeff(H,4,i)*aa**i*bb**(k0-i) for i in range(k0+1)))

def pure_rat(A):
    assert all(i==j==r==s==0 for i,j,k,r,s in A.to_dict())
    t=A.to_dict()
    return P([t.get((0,0,i,0,0),0) for i in range(A.degrees()[2]+1)])

@lru_cache(None)
def zero_pivot():
    cuts,ua,gs,ss=gates()
    U,V,d0,d1,d2=ua
    assert pure_rat(d1).gcd(pure_rat(d2))==1
    aa,bb=red(d2-2*d1),red(5*d2)
    R0=homog_sub(U,aa,bb)
    R=quot_any(R0,d2)
    assert R and R.degrees()[2]==12
    RP=pure_rat(R)
    assert RP.degree()==12
    print('zero fifth pivot exact diagonal (raw,deflated)',R0.degrees()[2],R.degrees()[2],flush=True)
    return RP,aa,bb

if __name__=='__main__':print(zero_pivot())
