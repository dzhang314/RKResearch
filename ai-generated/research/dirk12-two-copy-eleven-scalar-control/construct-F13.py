#!/usr/bin/env python3
"""Exact F13 positive-control search for the two-copy, eleven-scalar route."""
from itertools import combinations,permutations
from functools import lru_cache
from math import prod,comb
from pathlib import Path
from collections import Counter
import json

p=13
inv=lambda n:pow(n%p,-1,p)
def poly(X):
    r=[1]
    for a in X:r=[(u-a*v)%p for u,v in zip([0]+r,r+[0],strict=True)]
    return r
def val(f,x):
    r=0
    for a in reversed(f):r=(r*x+a)%p
    return r
def mul(a,b):
    g=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):g[i+j]=(g[i+j]+x*y)%p
    return g
def IP(f):return (0,*(a*inv(i+1)%p for i,a in enumerate(f)))
def I(f):return val(IP(f),1)
def I_delta(f):return -I(mul(f,mul((0,1),poly((1,1,1)))))*(-inv(6))%p
def card(xs):
    return {x:[u*inv(prod(x-y for y in xs if y!=x))%p for u in poly(y for y in xs if y!=x)] for x in xs}
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%p
def mm(A,v):return [dot(a,v) for a in A]
def mulv(a,b):return [x*y%p for x,y in zip(a,b,strict=True)]
def co_trees(A,N):
    V=[]
    for n in range(1,N+1):
        f=[]
        def parts(k,i,d,v):
            if not k:f.append((n,n*d,v,mm(A,v)));return
            for j in range(i,len(V)):
                u,k0,w,b=V[j]
                if u>k:break
                parts(k-u,j,d*k0,mulv(v,b))
        parts(n-1,0,1,[1]*len(A))
        assert len(f)==(1,1,2,4,9,20,48,115,286,719,1842,4766)[n-1]
        V+=f
    return V

def rref_dims(A,n):
    M=[list(a) for a in A];S=[]
    z=0
    for j in range(n):
        i=next((k for k in range(z,len(M)) if M[k][j]),None)
        if i is None:continue
        M[z],M[i]=M[i],M[z]; q=inv(M[z][j])
        M[z]=[a*q%p for a in M[z]]
        for k in range(len(M)):
            if k!=z and (a:=M[k][j]):M[k]=[(u-a*v)%p for u,v in zip(M[k],M[z],strict=True)]
        S.append(j);z+=1
    return M,S
def solve(cols,t):
    A=[[ *v,b] for v,b in zip(zip(*cols,strict=True),t,strict=True)]
    R,S=rref_dims(A,len(cols))
    if len(S)!=len(cols) or any(any(x) for x in R[len(S):]):return None
    return [r[-1] for r in R[:len(S)]]

def stem(a,z,u):
    d=(3-5*a)*inv(5-10*a)%p
    s0=(5*a*a-3*a)*inv(2*a-1)%p
    t=(s0+1)*inv(3)%p
    s=(2*t-1)%p
    g=z*inv(2*t)%p
    c=[0,g*a*inv(4)%p,g*a*inv(2)%p,g*a%p,g*d%p,g,g*t%p,g*s%p,z,u]
    P=(0,5,6,7,8,9)
    donors=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
            (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),P)
    rows=[[0]*10 for _ in c]
    for i,ss in enumerate(donors):
        if not ss:continue
        labs=tuple(c[j] for j in ss)
        if len(set(labs))!=len(labs):return None
        C=card(labs)
        for j in ss:rows[i][j]=val(IP(C[c[j]]),c[i])
    V=co_trees(rows,7)
    L=card(tuple(c[i] for i in P))
    F=[]
    for n,d,b,_ in V:
        if n<7:
            if any(b[i]!=n*inv(d)*pow(c[i],n-1,p)%p for i in P):return None
        else:
            w=[-sum(b[i]*L[c[i]][j] for i in P)%p for j in range(6)]+[n*inv(d)%p]
            if val(w,z) or val(w,u):return None
            F.append(w)
    FF,S=rref_dims(F,7)
    if len(S)!=3:return None
    return rows,c,P,L,FF[:3]

def fit(grid,body,head,order,oldZ,oldU,bank):
    w={a:I(L) for a,L in card(grid).items()}
    D={a:I_delta(L)*inv(a)%p for a,L in card(body).items()}
    assert all(sum(v*pow(a,j,p) for a,v in D.items())%p==I_delta((0,)*(j-1)+(1,)) for j in range(1,9))
    assert all(sum(v*pow(a,j,p) for a,v in w.items())%p==inv(j+1) for j in range(12))
    x=[1,*head,*order,oldU,oldZ]; assert len(x)==10 and set(x)==set(grid)-{0}
    y=[(1-a)%p for a in x]
    K=[[0]*10 for a in x]
    ww=[[w[a]*pow(b,j,p)%p for a,b in zip(x,y)] for j in range(6)]
    delta=[D.get(a,0) for a in x]
    vv=mulv(x,delta)
    G=[(q*inv(6)+d)%p for q,d in zip(ww[3],delta)]
    XG=mulv(x,G)
    R=(ww[1],[a*inv(2)%p for a in ww[2]],[(a*inv(2)+b)%p for a,b in zip(ww[3],delta)],
      [((a+3*b*d)*inv(2))%p for a,b,d in zip(ww[4],y,delta)])
    P=card(tuple(y[:4]))
    for i in range(1,4):
        K[i][0]=w[x[i]]*y[i]*inv(2*w[1])%p; K[i][i]=y[i]*inv(2)%p
    for i in range(4,10):
        K[i][i]=y[i]*inv(4)%p
        Z=[(v[i]-K[i][i]*u[i])%p for v,u in zip(R,ww[:4])]
        for j in range(4):K[i][j]=dot(P[y[j]],Z)*inv(w[x[j]])%p
    def var(i):
        z=[0]*10
        z[4]=-inv(delta[4]*(x[i]-x[4]))%p
        z[i]=inv(delta[i]*(x[i]-x[4]))
        for j in range(4):
            z[j]=-sum(z[k]*w[x[k]]*val(P[y[j]],y[k]) for k in (4,i))*inv(w[x[j]])%p
        assert all(not dot(z,q) for q in (*ww[:4],delta)) and dot(z,vv)==1
        return z
    Vu=var(5)
    V4=[(u-v)%p for u,v in zip(var(6),Vu)]
    alpha=dot(V4,ww[4])
    if not alpha:return None
    V4=[u*inv(alpha)%p for u in V4]
    assert dot(V4,vv)==0 and dot(V4,ww[4])==1
    A0,c,pp,L,F=bank
    F0=[[val(f,z) for z in x] for f in F]
    q4=mm(F0,[(a*inv(5)-b)%p for a,b in zip(ww[5],mm(K,ww[4]))])
    qX=mm(F0,[(-a)%p for a in mm(K,XG)])
    qU=[(a+b*inv(6))%p for a,b in zip(qX,q4)]
    beta=dot(Vu,ww[4])
    q4p=[(a-beta*b)%p for a,b in zip(q4,qU)]
    cut=lambda xs:[[F0[j][i] for j in range(len(F0))] for i in xs]
    T=solve(cut((5,6,7)),qU); S=solve(cut((6,7)),q4p)
    if T is None or S is None:return None
    for j,k in zip((5,6,7),T):
        K[j]=[(a+k*b)%p for a,b in zip(K[j],Vu)]
    for j,k in zip((6,7),S):
        K[j]=[(a+k*b)%p for a,b in zip(K[j],V4)]
    assert mm(F0,mm(K,ww[4]))==[(a*inv(5))%p for a in mm(F0,ww[5])]
    assert not any(mm(F0,mm(K,XG)))
    assert all(mm(K,u)==v for u,v in zip(ww[:4],R))
    assert mm(K,delta)==[(b*d*inv(4))%p for b,d in zip(y,delta)]
    # Assemble literal two-copy tableau.
    A=[a+[0]*10 for a in A0]; b=[w[0]]+[0]*9+[w[a] for a in reversed(x)]
    T=[[K[9-j][9-i] if j<=i else 0 for j in range(10)] for i in range(10)]
    xs=x[::-1]
    for i,xi in enumerate(xs):
        v=[0]*10
        for a in pp:
            l=L[c[a]]
            v[a]=(val(IP(l),xi)-sum(T[i][j]*val(l,xs[j]) for j in range(i+1)))%p
        A.append(v+T[i])
    for i,j in enumerate((8,9)):
        v=[0]*20
        for k in range(i+1):
            v[10+k]+=T[i][k];v[8+k]-=T[i][k]
        assert A[10+i]==[(x+y)%p for x,y in zip(A[j],v)]
    for i,j in enumerate((8,9)):
        for row in A:row[j]=(row[j]+row[10+i])%p
        b[j]=(b[j]+b[10+i])%p
    keep=[i for i in range(20) if i not in (10,11)]
    A=[[A[i][j] for j in keep] for i in keep]; b=[b[i] for i in keep]
    assert len(A)==18 and A[0][0]==0 and A[1][1] and all(not any(r[i+1:]) for i,r in enumerate(A))
    return A,b

def main():
    configs=[((0,1,2,3,4,5,7,9,10,11,12),(3,4,5,7,9,12),(5,7,9)),
             ((0,1,3,4,5,6,7,8,9,10,11),(3,5,7,8,10,11),(3,7,11))]
    h=Counter()
    for W,C,copies in configs:
        H=tuple(a for a in W if a not in (0,1,*C)); assert len(H)==3
        for z,u in permutations(copies,2):
            tail=next(a for a in copies if a not in (z,u))
            sites=tuple(a for a in C if a not in copies)
            for a in range(1,p):
                try:o=stem(a,z,u)
                except ValueError:continue
                if o is None:continue
                h['valid rank-three old bank']+=1
                for seq in permutations(sites):
                    h['chronologies']+=1
                    q=fit(W,C,H,seq+(tail,),z,u,o)
                    if q is None:continue
                    A,b=q
                    h['matrix receipts']+=1
                    V=co_trees(A,12)
                    for n,d,v,_ in V:assert d*dot(b,v)%p==1,(n,d)
                    print('A valid literal two-copy 18-stage control in F13;',
                          'a,z,u=',a,z,u,'body/head chronology=',seq+(tail,),H,flush=True)
                    print('all conditions',len(V),'positive and exact by size-13 factorial',flush=True)
                    Path('tableau18-F13.json').write_text(json.dumps(dict(p=p,order=12,A=A,b=b),separators=(',',':'))+'\n')
                    print(h);return
    print('no control in this regular symmetric-old stencil',h)
if __name__=='__main__':main()
