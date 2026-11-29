#!/usr/bin/env python3
"""Direct rational checks of the paid low block and its one missing top direction."""
from fractions import Fraction as Q
from math import gcd,lcm,prod,factorial
from pathlib import Path
import json

def rr(A,b):
    m=len(b); n=len(A[0]); T=[list(r)+[v] for r,v in zip(A,b,strict=True)];p=[]
    for j in range(n):
        i=len(p); k=next((k for k in range(i,m) if T[k][j]),None)
        if k is None:continue
        T[i],T[k]=T[k],T[i];t=T[i][j];T[i]=[v/t for v in T[i]]
        for k in range(m):
            if k!=i and (t:=T[k][j]): T[k]=[x-t*y for x,y in zip(T[k],T[i],strict=True)]
        p.append(j)
    assert not any(r[-1] for r in T[len(p):])
    q=[Q(0)]*n
    for k,j in enumerate(p):q[j]=T[k][-1]
    B=[]
    for j in range(n):
        if j in p:continue
        r=[Q(0)]*n;r[j]=1
        for k,i in enumerate(p):r[i]=-T[k][j]
        B.append(r)
    return q,B,len(p)

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def sc(s):return list(map(Q,s))
def outside(n):
    while (g:=gcd(n,2310))>1:n//=g
    return n

def main():
    root=Path(__file__).resolve().parent
    o=json.loads((root/'reverse17.json').read_text())
    X,W,G,J,H=(sc(o[z]) for z in ('x','w','G','J','H'));w0=Q(o['w0']);K=[sc(r) for r in o['K']]
    n=len(X);Y=[1-x for x in X];Ws=[[w*y**i for w,y in zip(W,Y)] for i in range(6)]
    assert n==11 and all(sum(w*x**i for w,x in zip(W,X))+(w0 if i==0 else 0)==Q(1,i+1) for i in range(12))
    assert len({0,*X})==12 and all(X[-3+i]==z for i,z in enumerate(map(Q,('1/3','1/4','1/6'))))
    assert all(not v for i,r in enumerate(K) for v in r[i+1:])
    assert all(outside(v.denominator)==1 for seq in (W,G,J,H,X,*K,(w0,)) for v in seq)
    assert all(not sum(x**i*g for x,g in zip(X,G)) for i in range(1,9))
    assert all(not sum(x**i*g for x,g in zip(X,L)) for L in (J,H) for i in range(1,8))
    assert J==[(Q(425,648)+Q(73,162)*y)*g for y,g in zip(Y,G)]
    assert H==[y*g/2 for y,g in zip(Y,G)]
    vec=[*Ws[:4],G];rhs=[Ws[1],[v/2 for v in Ws[2]], [v/3+g for v,g in zip(Ws[3],G)],
                          [v/4+j for v,j in zip(Ws[4],J)],H]
    assert all([dot(r,v) for r in K]==w for v,w in zip(vec,rhs))
    print('Rows:',n,'all twelve scalar moments, cubic/quartic moments and all 55 low dot products: passed.')
    print('Released multipliers in y: J/G = 425/648 + (73/162)y; H/G = y/2.')
    assert J[2]!=3*Y[2]*G[2]/2
    XG=[x*g for x,g in zip(X,G)];F=[[x**(i+1)*prod(x-z for z in X[-3:]) for x in X] for i in range(3)]
    tests=[v for f in F for v in (sum(f[i]*(dot(K[i],Ws[4])-Ws[5][i]/5) for i in range(n)),
                                   sum(f[i]*dot(K[i],XG) for i in range(n)))]
    assert [i for i,v in enumerate(tests) if not v]==[0,1,3,4]
    # All rowwise variations preserving the five actual low reads. The last
    # three rows disappear from every top pairing because F vanishes there.
    var=[]
    for i in range(n-3):
        _,B,_=rr([v[:i+1] for v in vec],[Q(0)]*5)
        for v in B:var.append((i,dot(v,Ws[4][:i+1]),dot(v,XG[:i+1])))
    M=[[f[i]*v[j] for i,*v in var] for f in F for j in range(2)]
    assert len(var)==6 and rr(M,[Q(0)]*6)[2]==5
    c=sc(('-589875/21251072','5/8','747175/10625536','-19/12','-117975/2656384','1'))
    # The two quadratic polynomials of the dual row both vanish at the
    # last two active clocks. At the sixth row they cancel its one direction.
    assert all(sum(c[2*k+j]*X[i]**k for k in range(3))==0 for i in (6,7) for j in range(2))
    assert [i for i,a,b in var]==[5,6,6,7,7,7]
    assert c[4]*var[0][1]+c[5]*var[0][2]==0
    const=Q(1186309,7931920121856)
    assert all(not dot(c,col) for col in zip(*M,strict=True)) and dot(c,tests)==const
    assert rr([r+[t] for r,t in zip(M,tests)],[Q(0)]*6)[2]==6
    p=[outside((const/a).denominator) for a in c]
    assert p==[13,20753,247,394307,13,20753]
    print('Actual top residuals in moment order k=0,1,2, reading W4 then XG:',list(map(str,tests)))
    print('Rank of top variations, augmented rank:',5,6)
    print('Fixed left-null pairing:',str(const),'unpaid six hypothetical residual denominators:',p)
    d=json.loads((root/'tableau17.json').read_text())['common_denominator']
    assert d==115862216497596232131958485811200000 and factorial(12)**7%d==0
    num=(73693400406650707,20860666459781823469)
    assert 6850416097404210947*num[0]-24200111601969112*num[1]==1
    print('Physical denominator divides (12!)^7; two grade-12 numerators have Bezout combination 1.')
if __name__=='__main__':main()
