"""Literal strict old cubic bank with two rough true-cubic-average copies."""
from fractions import Fraction as Q
from itertools import product
from runpy import run_path
from pathlib import Path
from hashlib import sha256
import os
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=RDIR/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(src.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
P=run_path(str(src))
rank=P['rank'];solve=P['solve']
Z=Q(0);O=Q(1)
sumr=lambda A:[sum(row,Z) for row in A]
dot=lambda x,y:sum((u*v for u,v in zip(x,y)),Z)
sc=lambda x,k:[u*k for u in x]
pad=lambda v,n:list(v)+[Z]*(n-len(v))
add=lambda x,y,k=O:[u+k*v for u,v in zip(pad(x,max(len(x),len(y))),pad(y,max(len(x),len(y))))]
ev=lambda f,t:sum((u*t**j for j,u in enumerate(f)),Z)
choose=lambda i,n:[Q(i==j)for j in range(n)]
integ=lambda f:[Z]+[u/Q(j+1)for j,u in enumerate(f)]
sol=lambda A,b:[u[0]for u in solve(A,[[x]for x in b])]
def construct(a,b,r,x,alpha=Q(1,2)):
    # old horizon is normalized to 1; x is the raw b<-a coefficient.
    L=[[],[a],[b-x,x]]
    c=[Z,a,b]
    d=[dot(u,c)-y*y/2 for u,y in zip(L,c,strict=True)]
    e3=[dot(u,[y*y for y in c])-y**3/3 for u,y in zip(L,c,strict=True)]
    h=[dot(u,d)for u in L]
    F=[[d[j],d[j]*c[j]]for j in (1,2)]
    E=sol(F,e3[1:]); J=sol(F,h[1:])
    e0,j0=ev(E,O),ev(J,O)
    R=sol([[y*y-e0*y for y in c[1:]],[di-j0*y for di,y in zip(d[1:],c[1:])]],
          [O/3-e0/2,-j0/2])
    L.append([1-sum(R,Z)]+R);c.append(O);d.append(dot(L[3],c)-O/2)
    assert d[3]!=Z
    dS= -alpha*d[3]/(1-alpha)
    S=sol([c[1:],[y*y for y in c[1:]],d[1:]],[O/2+dS,O/3+e0*dS,j0*dS])
    L.append([1-sum(S,Z)]+S);c.append(O);d.append(dS)
    b0=[c[i]*d[i]for i in range(5)]
    eP=add(sc(choose(3,5),alpha),choose(4,5),1-alpha)
    bP=add(sc(pad(L[3],5),alpha),pad(L[4],5),1-alpha)
    assert dot(bP,c)==O/2 and dot(bP,[y*y for y in c])==O/3 and dot(bP,d)==Z
    Cp=[y**3 for y in c]
    MP=[dot(bP,Cp)-O/4,dot(bP,b0)]
    assert MP[1]!=Z
    nr=[O]*5; rows=[nr,c,[y*y for y in c],d,Cp]
    h=sol(rows,[Z]*4+[O])
    MH=[O,dot(h,b0)]
    A=r*r*(3-2*r);B=r*r*(r-1)
    base=add(add(sc(choose(0,5),r-A-B),bP,A),eP,B)
    MR0=[dot(base,Cp)-r**4/4,dot(base,b0)]
    det=lambda x,y:x[0]*y[1]-x[1]*y[0]
    lam=-det(MR0,MP)/det(MH,MP)
    BR=add(base,h,lam)
    MR=[dot(BR,Cp)-r**4/4,dot(BR,b0)]
    nu=MR[1]/MP[1]
    assert MR==sc(MP,nu) and nu!=Z and rank([MP,MR])==1
    L.append(BR); c.append(r);d.append(Z)
    assert sumr(L)==c
    D=solve([[O,t,t*t,t**3,f,t*f]for t,f in zip(c,d,strict=True)],
            [choose(i,6)for i in range(6)])[:4]
    def check(L,D):
        c=sumr(L)
        W={'':([O]*6,[O])}
        V={}
        for j in range(1,5):
            for u in product('LY',repeat=j):
                key=''.join(u)
                old,f=W[key[1:]]
                W[key]=([dot(v,old)for v in L],integ(f)) if key[0]=='L' else ([a*b for a,b in zip(c,old)],[Z]+f)
                V[key]=add(W[key][1],[dot(row,W[key][0])for row in D],-O)
                if j<=3:assert not any(V[key])
        assert rank([V[w]for w in V if len(w)==4])==3
        assert rank([V[w]for w in V if len(w)==4 and w[0]=='Y'])==2
        P0=sumr(L)[3]; R0=sumr(L)[5]
        assert all(ev(v,R0)==nu*ev(v,P0)for k,v in V.items()if len(k)==4)
        return W,V
    W,V=check(L,D)
    assert all(ev(u,O)==v for u,v in zip(zip(*D),pad(eP,6)))
    assert all(ev(u,r)==v for u,v in zip(zip(*D),choose(5,6)))
    q=add(pad(bP,6),[ev(integ(f),O)for f in zip(*D)],-O)
    assert dot(q,[y**3 for y in c])==MP[0] and dot(q,[y*di for y,di in zip(c,d)])==MP[1]
    assert add(pad(BR,6),[ev(integ(f),r)for f in zip(*D)],-O)==sc(q,nu)
    assert L[4][3]!=Z
    return L,D,W,V,nu,q,check

def example():
    H=Q(13,50)
    a=Q(1,25)/H;b=Q(13,100)/H;r=Q(37,50)/H
    x=Q(9049,16336)
    L,D,_,_,nu,q,check=construct(a,b,r,x)
    assert nu==-Q(47915,1859) and r*r+nu!=0 and (r**3+nu)/(r*r+nu)==a
    LR=[sc(v,H)for v in L]
    DR=[sc(v,H**(-j))for j,v in enumerate(D)]
    W,V=check(LR,DR)
    ps=[v for k,v in V.items() if len(k)==4]
    assert rank([[ev(integ(v),y)for y in (H,H*r,H*a)]for v in ps])==2
    assert rank([[ev(integ(v),y)for y in (H,H*r)]for v in ps])==2
    print('actual rank-three old deficit, real disputed primitive pair of rank one, and actual first-three primitive rank exactly two',
          'nu',nu,'t',H*a,flush=True)
    return LR,DR,W,V,nu,sc(q,H)
if __name__=='__main__':example()
