from first5_model import *
from first5_projection import project,mod2,divide
from flint import nmod_mpoly_ctx
from time import monotonic

def rear():
    _,_,(DL,na,nb,D,Lr,Hr,J,RA,RT)=model()
    hc=[red(a*na+b*nb) for a,b in zip((1,-20,90,-140,70),Kcoeff(r)+[zero])]
    x=1-g
    H,H1,H2,H3= [ev([hc[j]*prod(j-k for k in range(z)) for j in range(z,5)],x) for z in range(4)]
    # y is a formal physical gap, not the genuine early fifth.
    f=red(H*(y*y-4*g*y+2*g*g)+g*g*(y-2*g)*(-H1+H2*y/2-H3*y*y/6+hc[4]*y**3))
    k=1+2*y-y*y
    raw=red((y-2)*ev(hc,x-g*y)-(2*y+k*(y-2))*H)
    paid=mono_div(raw,y,4)
    assert f.degrees()[4]==paid.degrees()[4]==4
    assert at(f,4,g*y)==red(g*g*paid)
    rho=1-r
    L=red(3*(rho*rho-4*g*rho+2*g*g))
    N=red(2*(rho**3-6*g*rho*rho+9*g*g*rho-3*g**3))
    v=red(sum(red(coeff(f,4,i)*red(N**i*L**(4-i))) for i in range(5)))
    assert v.degrees()==(1,15,17,0,0)
    return v,L,N,tuple(hc),f

from math import prod
