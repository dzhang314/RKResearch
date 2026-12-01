"""Universal source degrees and all fixed Jacobi orientations."""
from itertools import permutations
import json
import sys

from flint import fmpq_mpoly_ctx,fmpz_mod_poly_ctx

def quo(a,z):
    q=[a[-1]]
    for c in reversed(a[1:-1]):q.append(c+z*q[-1])
    assert not (a[0]+z*q[-1])
    return q[::-1]
def ev(a,x):
    y=0
    for z in a[::-1]:y=y*x+z
    return y
def mul(F,G):
    Z=[0]*(len(F)+len(G)-1)
    for i,a in enumerate(F):
        for j,b in enumerate(G):Z[i+j]=Z[i+j]+a*b
    return Z
def add(F,G,sgn=1):
    Z=[0]*max(len(F),len(G))
    for i,a in enumerate(F):Z[i]=Z[i]+a
    for j,b in enumerate(G):Z[j]=Z[j]+sgn*b
    return Z
def hom(f,a,b):return sum(e*a**i*b**(len(f)-1-i) for i,e in enumerate(f))
def det(A):
    if len(A)==1:return A[0][0]
    v=0
    for j,a in enumerate(A[0]):
        if a:v=v+(-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]])
    return v

def body(t,P,rho):
    one=t**0; zero=0*t
    p=2*t; U=t**3
    H=mul([-rho,one],P)
    Hp,Ht=ev(P,p),ev(P,t)
    W=[20*t*t,-15*t,3*one]
    R=[-rho,one]
    S=1000*t**4+360*H[3]*t**3+120*H[2]*t*t+36*H[1]*t+9*H[0]
    T=2400*t**4+800*H[3]*t**3+240*H[2]*t*t+60*H[1]*t+9*H[0]
    k=t*T
    a=t*(p-rho)*Hp
    b=t*Hp-(p-rho)*(Hp+t*ev([i*h for i,h in enumerate(P) if i],p))
    L=[a-p*b,b]
    D3=add([U*v for v in P],[zero,zero,Ht*p,-Ht],-1)
    assert not ev(D3,t)
    E=add([4*U*u for u in mul(P,L)],[t*Hp*Hp*u for u in mul(mul([zero,one],W),R)],-1)
    e=quo(quo(E,p),p)
    assert len(e)==3
    def rem(F,G):
       Z=list(F)+[zero]*max(0,len(G)-1-len(F)); d=len(G)-1
       for i in range(len(Z)-1,d-1,-1):
          a=Z[i]/3
          for j,g in enumerate(G[:d]):Z[i-d+j]=Z[i-d+j]-a*g
       return Z[:d]
    prim=[zero]+[a/(j+1) for j,a in enumerate(mul([zero,-p,one],D3))]
    test3=rem(mul(prim[2:],L),[zero]+W)
    def om(q):
        qq=mul([p*p,-2*p,one],q)
        return det([rem(qq,[zero]+W),rem([zero]+qq,[zero]+W),test3])
    q=mul(R,[S*e[1]+k*e[2],S*e[2]])
    return S*rho-k,om(e),hom(e,k,S),om(q),S,e[2]

PRIME=479
ROOTS=[64,163,240,317,416]
D=[-1,20,-120,300,-330,132]
ORDERS=(5,29,17,39,4,7)
POWERS=(0,11,3,9,0,1)
FINAL=(5,18,14,30,4,6)

def normalize(bank,t):
    out=[z//t**k for z,k in zip(bank,POWERS)]
    assert all(g*t**k==f for f,g,k in zip(bank,out,POWERS))
    return out

def universal():
    ctx=fmpq_mpoly_ctx.get(['t','P0','P1','P2','rho'])
    t,a,b,c,rho=ctx.gens()
    full=body(t,[a,b,c,t**0],rho)
    assert tuple(f.degrees()[0] for f in full)==ORDERS
    assert tuple(f.degrees()[0] for f in normalize(full,t))==FINAL

def mod_orientations():
    K=fmpz_mod_poly_ctx(PRIME)
    t=K.gen()
    assert len(set(ROOTS))==5 and K(D).degree()==5
    assert all(K(D)(r)==0 and K(D).derivative()(r)!=0 for r in ROOTS)
    out=[]
    for xi,rho in permutations(ROOTS,2):
        P=quo(quo([K(a)/132 for a in D],K(xi)),K(rho))
        raw=body(t,P,K(rho))
        assert tuple(g.degree() for g in raw)==ORDERS
        vals=normalize(raw,t)
        assert tuple(g.degree() for g in vals)==FINAL
        tests=[]
        for f,g in zip(vals[::2],vals[1::2]):
            n,m=f.degree(),g.degree()
            one,u,v=f.xgcd(g)
            assert one==1 and f*u+g*v==1
            assert u.degree()<m and v.degree()<n
            F,G,U,V=([int(w[i]) for i in range(d)] for w,d in zip((f,g,u,v),(n+1,m+1,m,n)))
            raw=[0]*(n+m)
            for a,b in ((F,U),(G,V)):
                for j,x in enumerate(a):
                    for k,y in enumerate(b):raw[j+k]+=x*y
            raw[0]-=1
            assert all(c>=0 and c%PRIME==0 for c in raw)
            tests.append([n,m,F,G,U,V,[c//PRIME for c in raw],
                          pow(F[-1],-1,PRIME),pow(G[-1],-1,PRIME)])
        out.append([xi,rho,tests])
    return out

if __name__=='__main__':
    universal()
    bank=mod_orientations()
    print('Universal source degrees and t-power equalities passed; all 60 full-degree mod-479 Bézout gates pass.',file=sys.stderr)
    if '--json' in sys.argv:print(json.dumps(bank,separators=(',',':')))
