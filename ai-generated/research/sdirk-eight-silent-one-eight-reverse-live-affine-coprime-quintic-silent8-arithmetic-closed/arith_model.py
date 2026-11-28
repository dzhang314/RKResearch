"""Actual arithmetic-front normalized signed fourth and terminal constraints."""
from star_model import *

@lru_cache(None)
def arith():
    F,K,H,D,gs,fs=signed_fast('arithmetic')
    C0,X0,V,Delta,la,lb,a,b,x,c,k,R=gs
    A,B,ha,hb,H4=fs
    assert A==red(2+2*t) and B==red(3+4*t)
    E2=red((s-A)*(s-B))
    Lraw=quo(red(V*X0*(g*s-r)*ev(L4,g*s)-H4*at(R,4,g*s)),E2,4)
    Kc=quo(at(K,4,c),red(r-c),3)
    Kx=quo(at(K,4,x),red(r-x),3)
    T=red(k*(c-a)*(c-b)*Kc+2*(x-a)*(x-b)*Kx)
    cross=red((x-a)*(x-b)*(c-a)*(c-b))
    H1=quot_any(H,g)
    L=quot_any(Lraw,red(g**3*cross))
    assert H1 and L and T
    print('arithmetic source gates g,r,s sizes',
          [f.degrees()[2:] for f in (H1,L,T)],flush=True)
    weights=[max(int(gg+rr) for _,_,gg,rr,_ in f.to_dict()) for f in (H1,L,T)]
    print('joint gamma+pole weights',weights,flush=True)
    return (H1,L,T),(F,K,H,Lraw,D,gs,fs)
