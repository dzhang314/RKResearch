"""All genuine shared fifth source comparisons from the new rank-three quartic."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys
base=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=Path(environ.get('RK_RANKTHREE_DIR',str(base/'erk12-f8-twelve-scalar-rankthree-ten')))
assert sha256((src/'local.py').read_bytes()).hexdigest()=='363687f26e253d8225914b7f4b293559d3030da50753ea5b16fe110712dd22bc'
sys.path.insert(0,str(src))
from local import *


def vh5(Y,H,Q):
    return Vh(Y,H,Q)+[[y**4 for y in Y],[y*y*h for y,h in zip(Y,H)],
                      [Q(1)]+[Q(0)]*(len(Y)-1)]


def read5(P,y,h,Q):
    r=read(P[:5],y,h,Q)+[h*ev(p,y,Q(0))for p in P[5:]]
    r[5]+=y**5/5
    return r


def pre5(B,Q,audit=lambda a:None):
    Y,H,C,G,P,D,z=B
    Y=Y[:5];H=H[:5];C=C[:5];G=G[:5]
    A=vh5(Y,H,Q)
    Z=Q(0)
    Q5=[interp(Y[1:],[(dot(g,A[j],Z)-(y**5/5 if j==5 else Z))/h
            for y,h,g in zip(Y[1:],H[1:],G[1:])],Q)for j in range(5,8)]
    P=[*P,*Q5]
    I,coef=aliases5(Y,H,P,Q,audit)
    assert len(coef)==3
    for g,y,h in zip(G[1:],Y[1:],H[1:]):
        for a,b in zip(A,read5(P,y,h,Q)):audit(dot(g,a,Z)-b)
    return Y,H,C,G,P,D,z,I,coef


def aliases5(Y,H,P,Q,audit=lambda a:None):
    A=vh5(Y,H,Q)
    I=chosen(A,Q)
    n=len(Y);Z=Q(0)
    C=[]
    for j in range(8):
        if j in I:continue
        v=solve(list(zip(*(A[i]for i in I))),A[j])
        u=[Z]*8;u[j]=Q(1)
        for i,a in zip(I,v):u[i]=-a
        for a in zip(*A):audit(dot(u,a,Z))
        Dp=[Z,Z,u[0]/2,u[1]/3,u[2]/4,u[5]/5]
        J=[Z]*4
        for p,c in zip(P,u):J=add(J,scale(p,c),Z)
        C.append((Dp,J))
    return I,C


def cross5(B,Q,audit=lambda a:None):
    y,h,c,G,P,D,z,I,coef=B
    Z=Q(0)
    m=[Z,Z]+nodal(y[1:],Q)
    return [quo(add(mul(a,d,Z),scale(mul(b,c,Z),-Q(1)),Z),m,Q,audit)
            for (a,b),(c,d) in combinations(coef,2)]


def next5(B,w,h,Q,check=lambda a:None):
    y,H,C,G,P,D,z,I,coef=B
    n=len(y)
    A=vh5(y,H,Q);rhs=read5(P,w,h,Q)
    g=solve([A[i]for i in I],[rhs[i]for i in I])
    for a,b in zip(A,rhs):check(dot(a,g,Q(0))-b)
    gamma=ev(D,w,Q(0))/h
    V=[*y,w],[*H,h],[*C,gamma],[*G,g],P,D,z
    I,C=aliases5(V[0],V[1],P,Q,check)
    return *V,I,C


if __name__=='__main__':
    from flint import fmpq as Q,fmpq_poly as Poly
    p=list(map(Q,['3/5','1/5','5/4','9/10','7/5','-31/40','13/40','-1/2','-1/2']))
    def audit(x):assert not x,x
    def live(x):assert x
    K=pre5(low_o(p,Q,audit,live),Q,audit)
    F=[Poly(v)for v in cross5(K,Q,audit)]
    assert all(p.degree()<=2 for p in F)
    assert F[0].gcd(F[1]).gcd(F[2]).degree()==0
    print('actual through-four feature rank five before w, three true fifth aliases including old-only tap')
    print('three exact desaturated at-most-quadratic crosses coprime on fixed rational early fixture')
