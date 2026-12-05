#!/usr/bin/env python3
"""Exact two-interior construction and odd-order combined first-order lift."""
from fractions import Fraction as F
from functools import cache
from math import prod,factorial
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify import construct,trees,fac,n
import sympy as S
Q=S.Rational

def tail_one_split(r,s,a,d):
    p=r+s+1
    C=S.zeros(p);e=S.zeros(p,1)
    for off,m,clock in ((0,r,0),(r,1,a),(r+1,s,1)):
        e[off]=1
        for i in range(m):C[off+i,off+i]=clock
        for i in range(1,m):C[off+i,off+i-1]=1
    C[r+1,r+1]=d
    P=S.Matrix.hstack(*[C**k*e for k in range(p)])
    b=S.Matrix([[Q(1,k+1)for k in range(p)]])*P.inv()
    rho=[b*C**(k-1)for k in range(1,s+1)]
    target=[(b-b*C**k)/k for k in range(1,s+1)]
    A=S.zeros(p)
    for j in range(r+1,p):
        ids=list(range(j+1,p));m=len(ids)
        if m:
            K=S.Matrix([[rho[k][i]for i in ids]for k in range(m)])
            v=K.inv()*S.Matrix([target[k][j]for k in range(m)])
            for i,q in zip(ids,v):A[i,j]=q
        if j>r+1:
            assert all((rho[k]*A)[j]==target[k][j]for k in range(s))
    ell0=(rho[-1]*A)[r+1]-target[-1][r+1]
    ellm= -ell0*(d/a)**r
    ids=list(range(r+1,p));K=S.Matrix([[rho[k][i]for i in ids]for k in range(s)])
    vals=K.inv()*S.Matrix([target[k][r]+(ellm if k==s-1 else 0)for k in range(s)])
    for i,q in zip(ids,vals):A[i,r]=q
    for j in range(r):A[:,j]=P[:,j+1]/(j+1)-A*(P[:,j]-S.eye(p)[:,j])
    assert all(A[i,j]==0 for i in range(p)for j in range(i,p))
    for k in range(1,r+1):assert A*P[:,k-1]==P[:,k]/k
    for k in range(1,s):assert rho[k-1]*A==target[k-1]
    assert ((rho[-1]*A-target[-1])*P[:,r])[0]==0
    return A,b,C,e

def two_interior(p):
    r=(p-2)//2;s=p-r-1
    a=Q(-1);d=Q(2);h=d-1
    A,b,C,e=tail_one_split(r,s,a,d)
    T=S.eye(p);off=r+1
    for i in range(s):
        for j in range(s):T[off+i,off+j]=0
    T[off,off]=1
    for k in range(s-1):
        if k==0:T[off+k+1,off]=1
        if k>=1:T[off+k+1,off+k]=1
        T[off+k+1,off+k+1]=-h
    A0=T*A*T.inv();b0=b*T.inv()
    assert all(A0[i,j]==0 for i in range(p)for j in range(i,p))
    assert b0[r+1]!=0 and b0[-1]!=0
    # exact nonzero singleton/last-tail weights from cardinal polynomial integration
    t=S.Symbol('t')
    qd=S.integrate(t**r*(t-a)*(t-1)**(s-1),(t,0,1))/(d**r*(d-a)*(d-1)**(s-1))
    qt=S.integrate(t**r*(t-a)*(t-d)*(t-1)**(s-2),(t,0,1))/((1-a)*(1-d))
    assert b0[r+1]==qd and b0[-1]==qt
    return A0,b0,[r,1,1,s-1]

def tail_derivative(p,a):
    A,b,C,e,r,s=construct(p,a);assert r==s
    C1=S.zeros(p);C1[r+1,r+1]=1
    P0=[e];P1=[S.zeros(p,1)]
    for k in range(1,p):
        P0.append(C*P0[-1])
        P1.append(C*P1[-1]+C1*P0[-2])
    P=S.Matrix.hstack(*P0);PD=S.Matrix.hstack(*P1)
    b1=-(b*PD*P.inv())
    Cs=[S.eye(p)];CD=[S.zeros(p)]
    for k in range(1,s+1):
        Cs.append(C*Cs[-1]);CD.append(C*CD[-1]+C1*Cs[-2])
    R0=[b*Cs[k]for k in range(s)]
    R1=[b1*Cs[k]+b*CD[k]for k in range(s)]
    L0=[(b-b*Cs[k])/k for k in range(1,s+1)]
    L1=[(b1-b1*Cs[k]-b*CD[k])/k for k in range(1,s+1)]
    A1=S.zeros(p)
    def fill(j,extra=0):
        ids=list(range(j+1,p));m=len(ids)
        if not ids:return
        K=S.Matrix([[R0[k][i]for i in ids]for k in range(m)])
        v=K.inv()*S.Matrix([L1[k][j]-(R1[k]*A)[j]+(extra if k==s-1 else 0)for k in range(m)])
        for i,q in zip(ids,v):A1[i,j]=q
    for j in range(r+1,p):fill(j)
    ell0=(R1[-1]*A+R0[-1]*A1-L1[-1])[r+1]
    fill(r,-ell0/a**r)
    for j in range(r):
        A1[:,j]=P1[j+1]/(j+1)-A*P1[j]-A1*(P0[j]-S.eye(p)[:,j])
    assert all(A1[i,j]==0 for i in range(p)for j in range(i,p))
    for j in range(r):assert A1*P0[j]+A*P1[j]==P1[j+1]/(j+1)
    for k in range(s-1):assert R1[k]*A+R0[k]*A1==L1[k]
    assert ((R1[-1]*A+R0[-1]*A1-L1[-1])*P0[r])[0]==0
    return A,b,A1,b1

def reflected_head_derivative(p,a):
    r=(p-1)//2;A,b,A1,b1=tail_derivative(p,1-a)
    G0=S.zeros(p);G1=S.zeros(p)
    for off,m,tail in ((0,r,False),(r,1,False),(r+1,r,True)):
        for i in range(m):
            for j in range(m):
                k=i+j
                if k<m:
                    G0[off+i,off+j]=b[off+k]
                    G1[off+i,off+j]=b1[off+k]
                if tail and i and j and k<=m:G1[off+i,off+j]-=b[off+k-1]
    Gi=G0.inv()
    E0=Gi*A.T*G0
    E1=Gi*(A1.T*G0+A.T*G1-G1*E0)
    P0=S.zeros(p);P1=S.zeros(p);P0[r,r]=1
    for j in range(r):
        P0[r+1+j,j]=(-1)**j # new head from old tail
        if j:P1[r+j,j]=(-1)**j
        P0[j,r+1+j]=(-1)**j # new tail from old head
    Pi=P0.inv()
    X0=Pi*E0*P0
    X1=Pi*(E1*P0+E0*P1-P1*X0)
    y0=b*P0;y1=b1*P0+b*P1
    B0,c0,_,_,_,_=construct(p,a)
    assert X0==B0 and y0==c0
    assert all(X1[i,j]==0 for i in range(p)for j in range(i,p))
    return X0,y0,X1,y1

def odd_lift(p,a=Q(1,4)):
    A,b,At,bt=tail_derivative(p,a)
    H,g,Ah,bh=reflected_head_derivative(p,a)
    assert A==H and b==g
    A1=At+Ah;b1=bt+bh
    r=(p-1)//2
    e=S.zeros(p,1);e[0]=e[r]=e[r+1]=1
    c1=S.zeros(p,1);c1[r+1]=1
    assert A1*e==c1
    return A,b,A1,b1

def check_tree_generic(A,b,blocks,A1=None,b1=None,lift=False):
    p=A.rows;AA=[[F(A[i,j])for j in range(p)]for i in range(p)]
    BB=list(map(F,list(b)));D=[[F(0)]*p for i in range(p)]if A1 is None else [[F(A1[i,j])for j in range(p)]for i in range(p)]
    db=[F(0)]*p if b1 is None else list(map(F,list(b1)))
    e=[F(0)]*p;off=0
    for m in blocks:e[off]=1;off+=m
    unit=(e,[F(0)]*p)
    @cache
    def av(t):
        x,dx=phi(t)
        return ([sum(AA[i][j]*x[j]for j in range(i))for i in range(p)],
                [sum(AA[i][j]*dx[j]+D[i][j]*x[j]for j in range(i))for i in range(p)])
    def mult(a,b):
        x,dx=a;y,dy=b;z=[F(0)]*p;dz=[F(0)]*p;off=0
        for l,m in enumerate(blocks):
            for i in range(m):
                for j in range(m):
                    k=i+j
                    if k<m:
                        z[off+k]+=x[off+i]*y[off+j]
                        dz[off+k]+=dx[off+i]*y[off+j]+x[off+i]*dy[off+j]
                    if lift and l==0 and k==m:dz[off+m-1]-=x[off+i]*y[off+j]
                    if lift and l==len(blocks)-1 and i and j and k<=m:dz[off+k-1]-=x[off+i]*y[off+j]
            off+=m
        return z,dz
    @cache
    def phi(t):
        z=unit
        for ch in t:z=mult(z,av(ch))
        return z
    count=0
    for k in range(1,p+1):
        for t in trees(k):
            x,dx=phi(t)
            assert sum(u*v for u,v in zip(BB,x))==F(1,fac(t)),(p,t)
            if lift:assert sum(u*v for u,v in zip(BB,dx))+sum(u*v for u,v in zip(db,x))==0,(p,t)
            count+=1
    return count

def physical(A,b,nodeblocks):
    p=A.rows;T=S.eye(p);off=0
    for nd in nodeblocks:
        m=len(nd)
        if m>1:
            for i in range(m):
                for j in range(m):T[off+i,off+j]=prod(nd[i]-nd[k]for k in range(j))if j<=i else 0
        off+=m
    E=T*A*T.inv();w=b*T.inv()
    assert all(E[i,j]==0 for i in range(p)for j in range(i,p))
    assert list(E*S.ones(p,1))==sum(nodeblocks,[])
    return E,w
def raw_res(A,b):
    p=A.rows;AA=[[F(A[i,j])for j in range(p)]for i in range(p)];bb=list(map(F,list(b)))
    @cache
    def av(t):
        x=phi(t);return [sum(AA[i][j]*x[j]for j in range(i))for i in range(p)]
    @cache
    def phi(t):
        z=[F(1)]*p
        for ch in t:z=[a*b for a,b in zip(z,av(ch))]
        return z
    delta=F(0);count=0
    for k in range(1,p+1):
        for t in trees(k):
            delta=max(delta,abs(fac(t)*sum(a*b for a,b in zip(bb,phi(t)))-1))
            count+=1
    M=max(F(1),*map(abs,bb),*(abs(v)for row in AA for v in row))
    return count,delta,M

if __name__=='__main__':
    for p in range(6,21,2):
        A,b,blocks=two_interior(p)
        msg=f"even p={p}: exact C(r), D(s−1), extra pairing and cardinal weights; pole {blocks[0]-1}"
        if p<=10:msg+=f"; {check_tree_generic(A,b,blocks)} exact limit weights"
        print(msg,flush=True)
    for p in range(5,20,2):
        A,b,A1,b1=odd_lift(p)
        r=(p-1)//2
        msg=f"odd p={p}: exact tail identities, reflected base/strict lower, combined clock; pole {2*r-3}"
        if p<=11:msg+=f"; {check_tree_generic(A,b,[r,1,r],A1,b1,True)} exact constant+linear weights"
        print(msg,flush=True)
    for p in (8,9,10,11):
        for den in (1000,100000):
            h=Q(1,den)
            if p%2==0:
                A,b,bl=two_interior(p);r=bl[0];m=r-1;q=1
                nodes=[[i*h for i in range(r)],[Q(-1)],[Q(2)],[1+i*h for i in range(r)]]
            else:
                A0,b0,A1,b1=odd_lift(p);A=A0+h*A1;b=b0+h*b1;r=(p-1)//2;m=2*r-3;q=2
                nodes=[[i*h*h for i in range(r-1)]+[-h],[Q(1,4)],[1+h]+[1+i*h*h for i in range(r-1)]]
            E,w=physical(A,b,nodes)
            k,d,M=raw_res(E,w)
            print(f"p={p}, h=1/{den}: {k} raw weights, delta/h^{q}={float(d/F(h)**q):.9g}, M h^{m}={float(M*F(h)**m):.9g}",flush=True)
