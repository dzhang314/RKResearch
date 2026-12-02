"""Exact three-word obstruction to the virtual last-twin repair in the moved chart."""
from sympy import symbols, factor, integrate, QQ
from sympy.polys.fields import field

def physical():
    K,s,u,dP,dS,b,k,a,q,r,v,alp=field('s u dP dS b k a q r v alp',QQ)
    Z,O=K.zero,K.one
    y=[Z,s,O,s,u,O]
    P=(dP+O/2)/s
    S=(s*s/2+dS-b)/s
    U=(u*u/2-r)/s-v
    G=[[],[s],[1-P,P],[s-S-b,S,b],[u-U-r-v,U,r,v],[1-a-q-v-k,a,q,v,k]]
    def L(W):
        return [sum((c*z for c,z in zip(R,W)),Z)for R in G]
    def pool(W):
        return W[:5]+[alp*W[2]+(1-alp)*W[5]]
    d=[t-y*y/2 for t,y in zip(L(y),y)]
    assert d[:5]==[Z,-s*s/2,dP,dS,Z]
    PA=lambda x:x*(x-1)*(x-s)
    probe1=pool(L([PA(x)for x in y]))
    assert probe1==[Z]*5+[(1-alp)*k*PA(u)]
    reader=pool(L([(x-s)*d for x,d in zip(y,d)]))
    pure=pool(L([x*(x-s)for x in y]))
    assert all(not (z-dP*w)for z,w in zip(reader,pure[:5]+[pure[5]-(1-alp)*k*u*(u-s)]))
    # In the old-at-p version, no predecessor of the virtual p donor set can read u.
    # Checking all five strict rows only needs their actual pure clock vector.
    y0=[Z,O,O,s,u]
    G0=[[],[O],[1-a,a],[s-b-q,b,q],[u-a-r-v,a,r,v]]
    for R in G0:
        assert not sum((c*PA(x)for c,x in zip(R,y0)),Z)
    print('both literal three-word support comparisons, including true normalized p-pool donor')

def integrals():
    T,X,S,U=symbols('T X S U')
    A=T*(T-1)*(T-S)
    B=T*(T-S)
    C=A*(T-U)
    def I(P):return integrate(P,(T,0,X))
    def II(P,y):return integrate(I(P),(X,0,y))
    assert factor(II(A,S)-S**4*(5-2*S)/60)==0
    assert factor(II(B,S)+S**4/12)==0
    assert factor(I(C).subs(X,S)+S**3*(3*S**2-5*S*U-5*S+10*U)/60)==0
    assert factor((3*S**2-5*S*U-5*S+10*U).subs(U,2*S/5)-S*(S-1))==0
    print('old at s: true double primitive fixes u=2s/5; pure fourth primitive forces s=1')
    assert factor(II(A,1)-(5*S-2)/60)==0
    assert factor(I(C).subs({X:1,S:QQ(2,5)})-(U-1)/60)==0
    print('old at p: true double primitive fixes s=2/5; pure fourth primitive forces u=1')

if __name__=='__main__':
    physical()
    integrals()
