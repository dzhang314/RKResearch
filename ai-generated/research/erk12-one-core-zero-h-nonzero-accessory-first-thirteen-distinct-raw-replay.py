"""First proper13, distinct real raw11/12: shared fixed pools and early consumer."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import sys

from sympy import Poly, symbols

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="666b69a5e555e8aa8e5f854fb756f08847cc65810a9a4d4e4810d042bf1fbe8f"
sys.argv=[str(prior),*sys.argv[2:]]
bank={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),bank)

p=283
grid=bank["roots"]
assert grid==[69,106,142,178,215]
inv,receipt=bank["inv"],bank["receipt"]
X=symbols("X")

def hull(labels):
    return Poly(prod(X-y for y in labels),X,modulus=p)

def moments(a,c,d,u,t):
    L=lambda y:bank["L"](y,a)*inv(120)%p
    M=lambda y:bank["M"](a,y)*inv(120)%p
    T=lambda y:y**3*(2*y*y-6*a*y+5*a*a)*inv(240)*inv(M(y))%p
    slope=(a-u)*(a-t)+u*t
    q=a*u*t*inv(slope)%p
    r=slope*inv(4*t*(2*u-a))%p
    assert q not in (0,1,*grid)
    dp=lambda y:prod(y-i for i in grid if i!=y)%p
    C=lambda y:M(y)*(y-a)*inv(L(y)*dp(y))%p
    return T,q,r,dp,C

def one_proper(a,c,d,u,t,r0):
    T,q,r,dp,C=moments(a,c,d,u,t)
    J=lambda y:(y-c)*(y-d)*(y-a)*r*(y-q)
    k=lambda y:-C(y)*dp(y)*r*(y-q)%p
    others=tuple(y for y in grid if y not in (a,r0))
    E=hull(())*0
    B=E
    for y in others:
        h=hull(z for z in others if z!=y)
        v=k(y)*inv(dp(y))%p
        E-=h*v*(T(y)+((y-r0)*T(a)+(a-y)*T(r0))*inv(r0-a))
        B-=h*v*(a-y)*inv(r0-a)
    F=Poly(J(X)-J(r0)*hull(y for y in grid if y!=r0).as_expr()*inv(dp(r0))
           -J(r0)*(X-a)*(X-r0)*B.as_expr()*inv(k(r0)),X,modulus=p)
    return E,F.exquo(hull((a,))),q

def at_pole(rr,j):
    E,_,q=one_proper(*rr,rr[j])
    return int(E.eval(q))%p

def away(rr,j):
    E,F,_=one_proper(*rr,rr[j])
    assert (E.degree(),F.degree())==(2,3)
    return int(E.resultant(F))%p

def solve(matrix,target):
    rows=[list(r)+[z] for r,z in zip(matrix,target)]
    det=1
    for i in range(len(rows)):
        pivot=next((j for j in range(i,len(rows)) if rows[j][i]%p),None)
        if pivot is None:
            raise ValueError("singular exact pivot")
        if pivot!=i:
            rows[i],rows[pivot]=rows[pivot],rows[i]
            det=-det
        h=rows[i][i]
        det=det*h%p
        rows[i]=[z*inv(h)%p for z in rows[i]]
        for j in range(len(rows)):
            if i!=j:
                r=rows[j][i]
                rows[j]=[(z-r*w)%p for z,w in zip(rows[j],rows[i])]
    return [r[-1] for r in rows],det%p

def two_off(a,c,d,u,t):
    T,q,r,dp,C=moments(a,c,d,u,t)
    Cu,Ct=C(u),C(t)
    (_,Zc,Zd),d3=solve([[1,1,1],[a,c,d],[T(a),T(c),T(d)]],
                       [Cu+Ct,u*Cu+t*Ct,T(u)*Cu+T(t)*Ct])
    J2=lambda y:(y-u)*(y-t)%p
    matrix,target=[],[]
    for y,Z in ((c,Zc),(d,Zd)):
        v=(1+Z*inv(C(y)))*J2(q)%p
        w=J2(y)
        matrix.append([v*y-w*q,v-w])
        target.append(w*q*q-v*y*y)
    edge,d2=solve(matrix,target)  # W2=X^2+edge[0] X+edge[1]
    return edge,d3,d2

def critical(rr,j):
    (B,C),_,_=two_off(*rr)
    q=(1+rr[j])*inv(2)%p
    return (q*q+B*q+C)%p

def early(rr,j):
    a,c,d,u,t=rr
    (B,C),_,_=two_off(*rr)
    Quad=bank["quad"](B,C)
    labels=[Quad(1-y) for y in (c,d,u,t)]+[Quad(1,-1),Quad(1+B,1)]
    return bank["early"](labels,j)

roles=[rr for rr in permutations(grid) if rr[1]<rr[2] and rr[3]<rr[4]]
pairs=[two_off(*rr) for rr in roles]
piv=[item[1:] for item in pairs]
origin=[(1+B+C)%p for (B,C),_,_ in pairs]  # W2(1): no exterior numerical origin here.
assert all(origin)
guard=[prod(t[i] for t in piv)%p for i in range(2)]+[prod(origin)%p]
assert (len(roles),guard)==(30,[234,183,201])
print("first-thirteen distinct paid moment, pair and origin",p,len(roles),guard)
assert receipt("first-thirteen distinct one proper",[
    ([(rr,r) for rr in roles for r in range(1,5)],at_pole),
    ([(rr,r) for rr in roles for r in (3,4)],away),
])==[(120,279,0),(60,131,0)]
triples=[j for j in permutations(range(6),3) if next((i for i in j if i>=4),None)==4]
assert receipt("first-thirteen distinct two off proper",[
    ([(rr,e) for rr in roles for e in range(1,5)],critical),
    ([(rr,j) for rr in roles for j in triples],early),
])==[(120,265,1),(1440,54,29)]
