"""Exact fraction-free paid ordinary arithmetic gap, and its first resultant."""
from first5_model import *
from first5_projection import project,mod2,divide
from flint import nmod_mpoly_ctx,nmod_poly
from time import monotonic

@lru_cache(None)
def tails():
    _,_,(DL,na,nb,D,Lr,Hr,J,RA,RT)=model()
    hc=[red(a*na+b*nb) for a,b in zip((1,-20,90,-140,70),Kcoeff(r)+[zero])]
    x,c,d=1-g,1-g-g*y,1-g-2*g*y
    k=1+2*y-y*y
    hr=-2+y+4*y*y-y**3; jr=2+3*y-12*y*y+4*y**3
    raw=red(hr*ev(hc,d)+2*jr*ev(hc,c)-k*jr*ev(hc,x))
    phi=mono_div(raw,y*y,4)
    assert phi.degrees()[4]==5 and coeff(phi,4,5)==red(-8*g**4*hc[4])
    a0=2*y*y*(y-1)
    a1=-2*y*(y-2)*(2*y-1)
    a2=(y-2)*(y-1)**2
    w=1-r
    R=red(6*a0*g*g*(w-g)+3*a1*g*(w*w-2*g*w)+2*a2*(w**3-3*g*w*w))
    assert R.degrees()==(0,3,3,0,3)
    assert at(R,4,one)==red(6*g*w*(w-2*g))
    assert at(R,4,2*one)==red(48*g*g*(w-g))
    return R,phi,hc

@lru_cache(None)
def exact_projection():
    U,P,_=tails()
    R=red(U.resultant(P,4))
    assert R.degrees()==(1,24,36,0,0)
    S=divide(R,g**2)
    assert S.degrees()==(1,24,34,0,0) and red(g**2*S)==R
    print('exact gap resultant bidegree(24,36), remove true gamma^2 only; primitive (24,34)',flush=True)
    return S,g**2
