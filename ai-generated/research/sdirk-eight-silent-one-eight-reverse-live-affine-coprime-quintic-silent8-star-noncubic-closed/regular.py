"""Fraction-free true ordinal gates, plus independent terminal derivative."""
from gates import *

@lru_cache(None)
def regular():
    (H,J,K4,K5,DK),(U,W,d0,d1,d2),gs,(F,K,D,H4,yy)=gates()
    C0,X0,V,Delta,la,lb,a,b,x,c,k,ell,R=gs
    Af=quo(a,g,2);Bf=quo(b,g,2)
    R4=at(R,4,g*s)
    R5=at(R,4,g*yy)
    M4=quo(red(V*X0*(g*s-r)*ev(L4,g*s)-H4*R4),red((s-Af)*(s-Bf)),4)
    MM=quot_any(red(at(M4,4,yy)-M4),red(yy-s))
    assert MM
    M5=red(U*MM-W*R5)
    kc=quo(at(K,4,c),red(r-c),3)
    kx=quo(at(K,4,x),red(r-x),3)
    term=red(k*(c-a)*(c-b)*kc+2*(x-a)*(x-b)*kx)
    unit=[g,la,lb,x-a,x-b,c-a,c-b,C0,X0,a-r,b-r,c-r,x-r,D,U]
    raw=[H,J,M4,M5,term]
    cross=red((x-a)*(x-b)*(c-a)*(c-b))
    div=[g,g,red(g**3*cross),red(g**3*cross),one]
    z=[]
    for N,G in zip(raw,div):
        q=quot_any(N,G)
        assert q and red(q*G)==N
        z.append(q)
    assert [q.degrees() for q in z]==[(1,2,13,2,3),(1,2,17,2,5),(0,2,17,2,4),(0,2,21,2,6),(1,2,29,3,0)]
    print('five primitive r/g/s gates', [q.degrees()[2:] for q in z],flush=True)
    assert all(f.degrees()[3]==2 for f in z[:4])
    return z,unit,raw
