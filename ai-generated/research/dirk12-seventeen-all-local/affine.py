#!/usr/bin/env python3
"""Exact full low/top body-block payment for first-three cofactor survivors."""
from fractions import Fraction as Q
from math import factorial,gcd,lcm,prod
from functools import cache
from collections import Counter
from pathlib import Path
from itertools import permutations
import argparse,json
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

@cache
def Ibeta(i,j):
    return Q(factorial(i)*factorial(j),factorial(i+j+1))
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True) if a and b)
def poly(xs):
    p=[Q(1)]
    for x in xs:p=[a-x*b for a,b in zip([0]+p,p+[0],strict=True)]
    return p
def val(p,x):
    r=0
    for a in p[::-1]:r=r*x+a
    return r
def I(p,j,i0=0):return sum(x*Ibeta(k+i0,j) for k,x in enumerate(p))
def unpaid(d):
    if not d:return 0
    while (z:=gcd(d,2310))>1:d//=z
    return abs(d)
def paid(a):return unpaid(a.denominator)==1
def rref(A,b):
    n=len(A[0]);Z=[list(u)+[v] for u,v in zip(A,b,strict=True)]
    pivs=[];r=0
    for j in range(n):
        p=next((k for k in range(r,len(Z)) if Z[k][j]),None)
        if p is None:continue
        Z[r],Z[p]=Z[p],Z[r];d=Z[r][j];Z[r]=[Q(a)/d for a in Z[r]]
        for k,a in enumerate(Z):
            if k!=r and (z:=a[j]):Z[k]=[x-z*y for x,y in zip(a,Z[r],strict=True)]
        pivs.append(j);r+=1
    if any(z[-1] for z in Z[r:]):return None
    w=[Q(0)]*n
    for i,j in enumerate(pivs):w[j]=Z[i][-1]
    B=[]
    for free in range(n):
        if free in pivs:continue
        k=[Q(0)]*n;k[free]=Q(1)
        for i,j in enumerate(pivs):k[j]=-Z[i][free]
        B.append(k)
    assert all(dot(u,w)==v for u,v in zip(A,b,strict=True))
    assert all(all(not dot(u,z) for u in A) for z in B)
    return w,B
def two_congruences(u,a,v,b):
    g=gcd(a,b)
    if (v-u)%g:return None
    c=b//g
    k=((v-u)//g*pow(a//g,-1,c))%c if c>1 else 0
    return (u+a*k)%(a*c),a*c
def pay_affine(q,B):
    d=len(B);bad=[unpaid(a.denominator) for a in q]
    if all(a==1 for a in bad):return q,('constant',)
    C=[]
    for i,a in enumerate(q):
        u=[v[i] for v in B]
        L=lcm(a.denominator,*(v.denominator for v in u))
        m=unpaid(L)
        if m==1:continue
        rhs=-int(L*a)
        z=[int(L*v)%m for v in u]
        g=gcd(m,*z)
        if rhs%g:return None,('coordinate obstruction',i,g,rhs)
        if g==m:continue
        C.append((tuple(v//g for v in z),rhs//g,m//g))
    if d==0:
        return None,('constant unpaid',)
    if d==1:
        res,mod=0,1
        for v,s,m in C:
            z=two_congruences(res,mod,s*pow(v[0],-1,m)%m,m)
            if z is None:return None,('CRT obstruction',res,mod,s*pow(v[0],-1,m)%m,m)
            res,mod=z
        if res>mod//2:res-=mod
        # Any integer representative works. Among small paid denominators,
        # choose a shorter signed representative of the same residue.
        t=min((Q(((res*u+mod//2)%mod)-mod//2,u) for u in (1,2,3,4,5,7,8,9,10,11,12,15,16,18,20,21,24,27,30,32,36,42,50,60,72,84,90,120,168)),key=lambda x:(abs(x.numerator).bit_length()+x.denominator.bit_length(),abs(x)))
        f=[a+t*z for a,z in zip(q,B[0],strict=True)]
        assert all(map(paid,f))
        return f,('CRT',res,mod,str(t))
    # More than one free coordinate: solve the congruences as genuine
    # integer equations with an additional slack coordinate per row.
    mC=len(C);n=d+mC
    A=[list(v)+[m if j==i else 0 for j in range(mC)] for i,(v,z,m) in enumerate(C)]
    b=[z for v,z,m in C]
    M=DomainMatrix([[ZZ(k) for k in row] for row in A],(mC,n),ZZ)
    P,U,V=smith_normal_decomp(M)
    assert P==U*M*V
    c=[sum(row[j]*b[j] for j in range(mC)) for row in U.to_list()]
    diag=P.to_list(); y=[0]*n
    for j in range(mC):
        g=diag[j][j]
        assert g
        if c[j]%g:return None,('Smith obstruction',j,int(g),int(c[j]))
        y[j]=c[j]//g
    yy=[int(dot(row,y)) for row in V.to_list()]
    f=[a+sum(v[i]*z for v,z in zip(B,yy)) for i,a in enumerate(q)]
    assert all(map(paid,f))
    return f,('Smith',d)

def body(B, rho):
    D={};L={}
    for x in B:
        p=poly(y for y in B if y!=x)
        dx=x*val(p,x);assert dx
        D[x]=-I(p,3,1)/(6*dx)
        L[x]=(I(p,1,1)-rho*I(p,2,1))/dx
    return D,L
def body_system(C,E,rho,D,L):
    A=[];b=[]
    slots=[(x,y) for j,x in enumerate(E) for y in E[:j+1]]
    for i in E:
        for v,w in [(D,(1-i)*D[i]/4),(L,(1-i)*L[i]/2-rho*D[i])]:
            A.append([v[y] if x==i else Q(0) for x,y in slots]);b.append(w)
    for k in range(3):
        f=([Q(0)]*k)+poly((Q(0),*C))
        for v,w in [({x:x*D[x] for x in E},I(f,5)/30-I(f,4)/24),
                    ({x:(1-x)*L[x] for x in E},I(f,3)/3-rho*I(f,4)/4)]:
            A.append([val(f,x)*v[y] for x,y in slots]);b.append(w)
    return slots,A,b
def run(paths,out):
    Cnt=Counter();seen=set()
    with out.open('w') as W:
        for p in paths:
            for raw in p.read_text().splitlines():
                Z=json.loads(raw)
                if Z['kind'] not in ('regular passing body cut','free rho passing body cut'):continue
                C=tuple(map(Q,Z['c']));t=Q(Z['t']);rho=Q(Z['rho'])
                U=[t if x is None else Q(x) for x in Z['layout']]
                a,b,c,d,g=U
                for bc in permutations((b,c)):
                    for dg in permutations((d,g)):
                        E=(a,*bc,*dg)
                        key=(C,E,rho)
                        if key in seen:continue
                        seen.add(key);Cnt['ordered candidate']+=1
                        D,L=body((*C,*E),rho)
                        assert D[a] and (1-a)*L[a]==4*rho*D[a]
                        sl,A,b=body_system(C,E,rho,D,L)
                        sol=rref(A,b)
                        if not sol:
                            Cnt['rational failure']+=1
                            print('rational failure:',C,E,rho,flush=True)
                            continue
                        q,B=sol
                        Cnt['rational full body']+=1
                        f,x=pay_affine(q,B)
                        if f is not None:
                            assert all(dot(u,f)==v for u,v in zip(A,b,strict=True))
                            print('PAID full body',C,E,rho,'free',len(B),'pay',x,flush=True)
                            Cnt['paid full body']+=1
                        else:
                            Cnt['unpaid full body']+=1
                            if Cnt['unpaid full body']<=8:print('unpaid body:',C,E,rho,'free',len(B),'obstruction',x,flush=True)
                        W.write(json.dumps(dict(c=list(map(str,C)),body=list(map(str,E)),rho=str(rho),
                            full_paid=f is not None,base=list(map(str,q)),space=[list(map(str,z)) for z in B],
                            paid_values=None if f is None else list(map(str,f)),
                            payment=x),separators=(',',':'))+'\n')
    print('full body fit',dict(Cnt),flush=True)
