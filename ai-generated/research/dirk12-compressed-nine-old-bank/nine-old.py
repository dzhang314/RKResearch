#!/usr/bin/env python3
"""Compressed nine-row exact old decoder, retaining real rooted residual rank."""
import sympy as S
from fractions import Fraction as Q
from math import lcm,prod
from pathlib import Path
from runpy import run_path
from functools import cache
import argparse,json
import early5 as E
M=run_path(str(Path(__file__).with_name('six-rank-three.py')))
a,z=S.symbols('a z')

def gauss(A,b):
    n=len(A); A=[[x for x in r]+[u] for r,u in zip(A,b,strict=True)]
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return None
        A[i],A[j]=A[j],A[i];ri=A[i];v=ri[i];ri=[x/v for x in ri];A[i]=ri
        for j in range(n):
            if i!=j and (v:=A[j][i]):A[j]=[x-v*y for x,y in zip(A[j],ri,strict=True)]
    return [ri[-1] for ri in A]

def d0(A,c):return [E.dot(r,[x**2 for x in c])-y**3/3 for r,y in zip(A,c,strict=True)]
def append(A,c,x,b):return [r+[Q(0)] for r in A]+[b],c+(x,)
def Bmom(c):return [[x**j for x in c] for j in range(len(c))]
def right(x,k):return [x**(j+1)/(j+1) for j in range(k)]

def prefix6(a0=Q(7,8),b0=0):
    D=json.loads(Path('early5.json').read_text()); A=[list(map(Q,r)) for r in D['A']];c=tuple(map(Q,D['c']));
    B,C,h,l,k,m,d,n0,n1,eq=M['deriv'](c,A)
    T=M['x']; qe = [Q(v.subs(T,a0)) for v in S.Poly(eq,M['g']).all_coeffs()]
    v=list(M['roots'](*qe))[b0]
    diag=Q((n0+n1*v).subs(T,a0)/d.subs(T,a0));hk=Q(h.subs(T,a0));kk=Q(k.subs(T,a0))
    b=[E.prim(P,a0)+v*(P[2]+P[3]*hk+P[4]*kk)-diag*evalp(P,a0) for P in E.cards(c)]+[diag]
    if not all(E.paid(v) for v in b):return None
    return append(A,c,a0,b)

def evalp(f,t):
    x=Q(0)
    for v in f[::-1]:x=x*t+v
    return x

def gate(A,c):
    G=d0(A,c); ids=(1,2,3,5)
    W={c[i]:1/(G[i]*prod(c[i]-c[j] for j in ids if i!=j)) for i in ids}
    M=tuple(sum(v*u**(j+1)*(u-1) for u,v in W.items()) for j in range(4))
    J0=M[2]-(a+z)*M[1]+a*z*M[0]
    J1=M[3]-(a+z)*M[2]+a*z*M[1]
    p0=-(3*z*z-5*(a+1)*z+10*a)
    p1=-(2*z*z-3*(a+1)*z+5*a)*z
    f=S.factor(p0*J1-p1*J0)
    return G,W,M,f

def p6(A0,c0,a0,G):
    c=c0+(a0,); T=Bmom(c)[:5]
    row=gauss(T+[G+[0],[x*g for x,g in zip(c,G+[0],strict=True)]],right(a0,5)+[Q(0)]*2)
    if row is None or not all(E.paid(v) for v in row):return None
    return append(A0,c0,a0,row)

def p7(A0,c0,z0,G):
    c=c0+(z0,); R=Bmom(c)[:6];G=G+[Q(0)]*(len(c)-len(G))
    D=[[x**j*g for x,g in zip(c,G,strict=True)] for j in range(3)]
    T=right(z0,6)+[Q(0)]*3
    for ids in ([*range(5),*range(6,9)],[*range(4),5,*range(6,9)],[*range(6),*range(6,8)]):
        L=R+D; u=gauss([L[i] for i in ids],[T[i] for i in ids])
        if u is not None and all(E.dot(v,u)==t for v,t in zip(L,T,strict=True)):
            if all(E.paid(v) for v in u):return append(A0,c0,z0,u)
            return None
    return None

def p8(A0,c0,u0,G):
    c=c0+(u0,); G=G+[Q(0)]*(len(c)-len(G)); R=Bmom(c)[:6];D=[[x**j*g for x,g in zip(c,G,strict=True)] for j in range(3)]
    row=gauss(R+D,right(u0,6)+[Q(0)]*3)
    if row is None or not all(E.paid(v) for v in row):return None
    return append(A0,c0,u0,row)

# Constant coefficient code for successive quadratic z-specialisations.
def rational_roots(P,var,d,s):
    Qs=[Q(x.subs(d,s)) for x in P.all_coeffs()]
    return M['roots'](*Qs) if len(Qs)==3 else (_ for _ in () )

def seek(a0=Q(7,8),b0=0,H=40,show=False):
    A0,c0=prefix6(a0,b0)
    G,W,Mom,f=gate(A0,c0)
    print('physical prefix',a0,b0,'Q moments',Mom,'f',f,flush=True)
    d,b,c=S.Poly(f,a).all_coeffs()
    print('discriminant',S.factor(b*b-4*d*c),flush=True)
    if show:return
    P=S.Poly(f,a); U=M['bounded'](H); prob=[M['to_poly'](v.subs(z,M['x'])) for v in P.all_coeffs()]
    tests={}; stats=[0]*4
    for z0 in U:
        if z0 in c0:continue
        for a1 in M['roots'](*(M['ev'](p,z0) for p in prob)):
            stats[0]+=1
            if a1 in (*c0,z0) or not E.paid(a1):continue
            stats[1]+=1
            T=p6(A0,c0,a1,G)
            if T is None:continue
            stats[2]+=1
            Y=p7(*T,z0,G)
            if Y is None:continue
            stats[3]+=1
            print('first paid copy pair a,z',a1,z0,flush=True)
            for u0 in U:
                if u0 in Y[1]:continue
                J=p8(*Y,u0,G)
                if J is None:continue
                A,c=J; F,R=E.rooted_audit(A,c,7)
                assert R[:6]==[0,0,0,1,2,3]
                assert all(not F[i][j] for i in range(37) for j in (0,4,6,7,8))
                assert all(not f[j] for f in F for j in (0,7,8))
                D=lcm(*(v.denominator for r in A for v in r)); print('COMPRESSED OLD PAID BANK',(a0,b0,a1,z0,u0),'D',D,flush=True)
                yield A,c,(a0,b0,a1,z0,u0),D
    print('search stats',stats,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('x',nargs='?',default='7/8');p.add_argument('branch',nargs='?',type=int,default=0);p.add_argument('--height',type=int,default=40);p.add_argument('--show',action='store_true');ns=p.parse_args()
    if ns.show:
        list(seek(Q(ns.x),ns.branch,ns.height,True))
    else:
        R=list(seek(Q(ns.x),ns.branch,ns.height));R.sort(key=lambda r:r[-1])
        if R:
            A,c,T,D=R[0]; path=Path('nine-old-'+str(ns.x).replace('/','_')+'-'+str(ns.branch)+'.json')
            path.write_text(json.dumps(dict(c=list(map(str,c)),A=[list(map(str,r)) for r in A],params=list(map(str,T))),separators=(',',':'))+'\n')
