from mixed_model import *
@lru_cache(None)
def ordinal(front):
    W,H,K,DD,T,V,R,raw=regular(front)
    (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx),(alpha,beta,Z)=setup(front)
    den=red((s-A)*(s-B))
    L=quo(red(V*alpha*(b-a)*at(T,4,g*s)*ev(L4,g*s)+H4*at(R,4,g*s)),den,4)
    cross=red((x-a)*(x-b)*(c-a)*(c-b))
    L0=quot_any(L,red(g**3*cross))
    assert L0 is not None and L.degrees()[2:]==(28,3,4) and L0.degrees()[2:]==(21,3,4)
    return W,H,L0,K
