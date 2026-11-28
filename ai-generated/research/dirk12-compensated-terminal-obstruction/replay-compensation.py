#!/usr/bin/env python3
"""Exact first-row quotient debit after a nonunit terminal compensation."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import prod,gcd,isqrt,factorial
C=tuple(map(Q,('1/9','1/6','1/4','1/2','2/3','5/6','3/2')))
def mk(p):
    def red(x):
        x=Q(x)
        return x.numerator*pow(x.denominator,-1,p)%p
    inv=lambda x:pow(x%p,-1,p)
    def poly(Z):
        r=[1]
        for z in Z:r=[-z*r[0]%p]+[(a-z*b)%p for a,b in zip(r,r[1:])]+[r[-1]]
        return r
    def integ(f,j=0):return sum(a*inv(i+j+1) for i,a in enumerate(f))%p
    def card(Z,x):
        U=[r for r in Z if r!=x]
        v=inv(prod(x-r for r in U))
        return [v*a%p for a in poly(U)]
    return red,inv,poly,integ,card

def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*z*det([u[:i]+u[i+1:] for u in M[1:]])
           for i,z in enumerate(M[0]) if z)

def local(p,b,c):
    red,inv,poly,I,card=mk(p)
    b,c=red(b),red(c)
    RR=tuple(map(red,C))
    X=(0,1,*RR,b,c)
    assert len(set(X))==len(X)==11 and I(poly(X))==0
    W={d:I(card(X,d)) for d in X}
    assert all(sum(w*d**j for d,w in W.items())%p==inv(j+1) for j in range(12))
    if not (W[1] and W[b] and W[c]):return None,"zero active scalar weight"
    P=(*RR,b,c)
    Cof=lambda x:inv(x*prod(x-d for d in P if d!=x))
    y=lambda x:(1-x)%p
    ws=lambda x,j:W[x]*pow(y(x),j,p)%p
    G={1:0,**{x:ws(b,3)*inv(6)*inv(Cof(b))*Cof(x)%p for x in P}}
    def dot(ww,vv):return sum(v*w for v,w in zip(vv,ww,strict=True))%p
    for j in range(1,9):
        assert sum(g*x**j for x,g in G.items())%p==0
    aff=[]
    for d,U in ((b,(1,b)),(c,(1,b,c))):
        tar=[ws(d,1),ws(d,2)*inv(2)%p,(ws(d,3)*inv(3)+G[d])%p]
        coeffs=[dot(card(tuple(map(y,U)),y(x)),tar[:len(U)])*inv(W[x])%p for x in U]
        assert [dot(coeffs,[ws(x,j) for x in U]) for j in range(3)]==tar
        J=(dot(coeffs,[ws(x,3) for x in U])-ws(d,4)*inv(4))%p
        H=dot(coeffs,[G[x] for x in U])
        aff.append((J*inv(G[d])%p,H*inv(G[d])%p))
    D,zeros=[],[]
    for d in RR:
        u=(d-b)*inv(c-b)%p
        j,h=[G[d]*((1-u)*v+u*w)%p for v,w in zip(aff[0],aff[1],strict=True)]
        U=(1,b,c,d)
        rhs=(ws(d,1),ws(d,2)*inv(2)%p,(ws(d,3)*inv(3)+G[d])%p,
            (ws(d,4)*inv(4)+j)%p,h)
        B=[[ws(x,k) for x in U]+[rhs[k]] for k in range(4)]+[[G[x] for x in U]+[rhs[4]]]
        d0=det(B)%p
        if not W[d]:zeros.append(d)
        D.append(d0)
    return D,(aff,zeros)

if __name__=='__main__':
    p=17
    red,inv,poly,I,card=mk(p); Z=(0,1,*map(red,C))
    outside=tuple(x for x in range(p) if x not in Z)
    assert all(any(I(poly((*Z,b)),j) for j in range(2)) for b in outside)
    live=[(b,c) for b,c in combinations(outside,2) if not I(poly((*Z,b,c)))]
    assert live==[(4,6),(8,16)]
    print('fixed C′ residues',Z,'exact compatible later pairs',live,flush=True)
    for b,c in ((4,6),(6,4),(8,16),(16,8)):
        v,w=local(17,b,c)
        assert v is not None and all(v)
        print('p=17 ordered later heads',(b,c),'affines / zero-weight next slots',w,'determinants',v,flush=True)
    strict=[('-1/3','-1/2',1601),('-1/3','1/3',179),('7/18','-1/2',277),
            ('7/18','1/3',991),('-1/2','1/3',23)]
    for b,c,p in strict:
        b0,c0=map(Q,(b,c))
        E=(134-133*(b0+c0)+132*b0*c0)/10264320
        e=abs(E.numerator)
        while (g:=gcd(e,factorial(12)))>1:e//=g
        assert e==p and all(p%a for a in range(2,isqrt(p)+1))
        for u,v in ((b,c),(c,b)):
            ans,info=local(p,Q(u),Q(v))
            assert ans is not None and all(ans)
            print('strict pair',p,u,v,'augmented det',ans,'zeros/aff',info,flush=True)
