"""Exact four-regular/one-contact reverse prefix, including original causal trace."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from model import solve,ev,dot

def poly(Y,V):
    return solve([[y**j for j in range(len(Y))]for y in Y],V)
def h(q):return q*q/2
def I(y,j):return y**(j+1)/(j+1)
def solve5(F,V):
    for c in combinations(range(5),4):
        try:s=solve([F[j]for j in c],[V[j]for j in c])
        except (AssertionError,StopIteration):continue
        assert [dot(r,s)for r in F]==V
        return s,c
    raise AssertionError('rank <4')
def initial(Y,ga,lam):
    s,t,r,x=Y
    gs,gt,gr,gx=ga
    z,o=Q(0),Q(1)
    assert gs==o
    V=[[],[o],[z,z],[o,z,z]]
    # Fix one free real first nonorigin actual response through cubic.
    fs,ft=-s*s/4,Q(1,7)
    es=h(s)-I(s,2)
    at=-2*ft/gt
    st=(h(t)-at)/s
    et=gt*(at+st*s*s-I(t,2))
    F=poly(Y[:2],[fs,ft]);E=poly(Y[:2],[es,et])
    assert F[0]*E[1]-F[1]*E[0]
    V.append([s-h(s),h(s),z,z])
    V.append([t-at-st,at,z,z,st])
    ar=-2*ev(F,r)/gr
    wr=solve([[v**j for v in Y[:2]]for j in (1,2)],[h(r)-ar,I(r,2)+ev(E,r)/gr-ar])
    V.append([r-ar-sum(wr),ar,z,z]+wr)
    def prime(Y,u):return prod(u-a for a in Y if a!=u)
    # The fourth row is chosen by the exact shifted leading recurrence on
    # the actual three earlier regular rows and its untouched earlier Euler.
    lamcoef=[z]*7
    for i,u in enumerate(Y[:3],4):
        lamcoef[i]=lam*ga[i-4]/prime(Y[:3],u)
    lamcoef=[a-sum(ga[i]*V[i+4][j]/prime(Y,Y[i])
                    for i in range(3)if j<len(V[i+4]))for j,a in enumerate(lamcoef)]
    rv=[a*prime(Y,x)/gx for a in lamcoef];rv[0]=x-sum(rv[1:])
    V.append(rv)
    geom=[z,o,z,o]+list(Y)
    for j in (1,2):
        assert [ga[i]*(dot(V[i+4],[u**j for u in geom])-I(Y[i],j)) for i in range(4)]==[
            z if j==1 else ev(E,y)for y in Y]
    actualF=[-ga[i]*V[i+4][1]/2 for i in range(4)]
    assert actualF==[ev(F,y)for y in Y]
    U=[o/g for g in ga];S=[y/g for y,g in zip(Y,ga)]
    def quo(v,nom):
        w=[ga[i]*(dot(V[i+4],v)-nom(y))for i,y in enumerate(Y)]
        W=poly(Y[:3],w[:3])
        assert ev(W,Y[3])==w[3]
        return W
    G=quo([y**3 for y in geom],lambda y:I(y,3))
    P=quo([z]*4+U,lambda _:z)
    H=quo([z]*4+S,lambda _:z)
    # At the special real q row use exact ratio gamma_star=1 on the
    # difference of the two same-label old histories, not a new mass.
    ai=-2*ev(F,o)
    feats=[[y**j for y in Y]for j in (1,2,3)]+[U,S]
    want=[-ai,ev(E,o)-ai,ev(G,o)-ai,ev(P,o),ev(H,o)]
    qtap,c=solve5(feats,want)
    V.append([o-ai-sum(qtap),ai,z,z]+qtap)
    assert ai and all(qtap) and ev(F,o)
    feats4=feats[:3]+[[b-a for a,b in zip(U,S)]]
    solve(feats4,[o]*4)  # actual later donor matrix pivot
    return V,(E,F,G,P,H),feats4,qtap,c
