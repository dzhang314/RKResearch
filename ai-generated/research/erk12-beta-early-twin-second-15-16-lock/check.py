"""Exact finite first-source/first-V8 repeated clock elimination."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-onset-six-early-endpoint-twin'))
from degree7 import *
from math import comb

X0=A(0);X1=A(1)
E0=lambda a:list(map(A,a))
Z4=E0(nod([A(0),A(e),A(x),d]))
def ell(P,k=1):
    return sum(A(v)*sum(A(Q((-1)**i*comb(k,i),j+i+1))for i in range(k+1))
               for j,v in enumerate(P))
def poly_in_x(a):
    return [X0]*max(0,a)+[X1]
def T0(j):
    return E0(mul([1,-1],[Q(i+1,(j+1)*(j+2))for i in range(j+1)]))
def shifted(p,i):
    return [X0]*i+p
def monic3(k):
    mu=[ell(shifted(Z4,j),k)for j in range(7)]
    M=[[mu[i+j]for j in range(3)]for i in range(3)]
    G=rect(M,[-mu[3+i]for i in range(3)],3)+[X1]
    assert all(not ell(shifted(mul(G,Z4),j),k)for j in range(3))
    return G

for name,k in [('kappa=-1/4',1),('kappa=0',2)]:
    G=monic3(k)
    mon=mul(G,Z4)
    assert ell(shifted(mon,3),k)
    # q_s(X)=G(X)/(X-s) at a root of G, as X-polynomial
    # whose entries are themselves polynomials in the symbolic clock s.
    q=[[G[1],G[2],X1],[G[2],X1],[X1]]
    if k==2:q=[xy(q[0],-1),add(q[0],xy(q[1],-1)),add(q[1],xy(q[2],-1)),q[2]]
    gates=[]
    for p in range(3):
        r=[X0]*3
        for j,c0 in enumerate(q):
            r=add(r,xy(c0,ell(mul(T0(j),shifted(Z4,p)))))
        gates.append(r)
    f=G
    for gate in gates:f=gcd(f,gate)
    print(name,'exact common gcd',f,flush=True)
    assert f==[X1]
    # Second copy at row15; first at the second or third V7 source.
    # For first=r, test both G=Z4(X-s) and XG; q=X-t.
    def op(pol,j): return ell(mul(pol,T0(j)))
    U=[[X0]*i+Z4 for i in range(3)]
    v0=[];v1=[]
    for p in range(2):
        def coeff(j):
            qq=[T0(j)] if k==1 else [add(T0(j+1),xy(T0(j),-1))]
            return [ell(mul(qq[0],U[p+1])),-ell(mul(qq[0],U[p]))]
        v0.append(coeff(1));v1.append(coeff(0))
    c=add(mul(v0[0],v1[1]),xy(mul(v0[1],v1[0]),-1))
    f=gcd(G,c)
    print(name,'first=r resultant gcd',f,flush=True)
    assert f==[X1]

    # For first=t, q=X-r, and G=Z4*G3/(X-t); r is a root of
    # that quadratic. Use its norm, with symbolic variable t.
    divco=[[G[1],G[2],X1],[G[2],X1],[X1]]
    K=[]
    for j in [0,1]:
        Tj=T0(j) if k==1 else add(T0(j+1),xy(T0(j),-1))
        z0=[X0]*3
        for i,w in enumerate(divco):z0=add(z0,xy(w,ell(mul(Tj,U[i]))))
        K.append(z0)
    m0,m1=K; norm=add(mul(m1,m1),add(mul(divco[1],mul(m0,m1)),mul(divco[0],mul(m0,m0))))
    f=gcd(G,norm)
    print(name,'first=t norm gcd',f,flush=True)
    assert f==[X1]
