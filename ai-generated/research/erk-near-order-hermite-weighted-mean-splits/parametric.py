#!/usr/bin/env python3
"""Rational Hermite quadrature and explicit coefficient formulas (no linear solve)."""
from pathlib import Path
from functools import cache
from math import comb,factorial
import sys,json,gmpy2 as G
Q=G.mpq;HERE=Path(__file__).resolve().parent
PR=HERE.parent/'erk-near-order-hermite-principal-profile'
if not PR.exists():PR=HERE.parent/'hermite-principal-profile'
sys.path.insert(0,str(PR))
from profile import histogram,terminal,clocks,Algebra,tableau as previous,seriesmul,inv
from newton_map import extmod,rowmat,rowvec
from core import gzwrite
import sympy as S

def pmul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if v:out[i+j]+=u*v
    return out
def ppow(a,n):
    v=[Q(1)]
    for _ in range(n):v=pmul(v,a)
    return v
def shift(a,c,m):
    """First m coefficients of a(c+Y)."""
    return [sum((v*comb(j,k)*c**(j-k)for j,v in enumerate(a)if j>=k),Q(0))for k in range(m)]
def integral(a):return sum((v/(j+1)for j,v in enumerate(a)),Q(0))

@cache
def weights(p,mid):
    r=(p-1)//2 if p%2 else (p-2)//2
    assert len(mid)==(1 if p%2 else 2) and len(set(mid))==len(mid)
    assert all(a not in (0,1)for a in mid)
    nodes=((Q(0),r),)+tuple((a,1)for a in mid)+((Q(1),r),)
    polys=[ppow([-a,Q(1)],m)for a,m in nodes];bb=[]
    for l,(a,m)in enumerate(nodes):
        P=[Q(1)]
        for j,P0 in enumerate(polys):
            if j!=l:P=pmul(P,P0)
        alpha=inv(shift(P,a,m),m)
        PP=P;mu=[]
        for j in range(m):
            mu.append(integral(PP));PP=pmul(PP,[-a,Q(1)])
        bb.extend(sum((alpha[k-j]*mu[k]for k in range(j,m)),Q(0))for j in range(m))
    return tuple(bb)

def powclock(p,mid,k):
    r=(p-1)//2 if p%2 else (p-2)//2
    return tuple(Q(i==k)for i in range(r))+tuple(a**k for a in mid)+tuple(Q(comb(k,j)if j<=k else 0)for j in range(r))

@cache
def factory(p,mid):
    """Return explicit lifted matrix, weights and algebra block indexing."""
    odd=bool(p%2);r=(p-1)//2 if odd else (p-2)//2;a=mid[0];off=r+len(mid)
    b=weights(p,mid);tail=b[-r:];B=list(reversed(tail))
    if not B[0]:raise ValueError('top tail weight zero')
    if not odd and not b[r+1]:raise ValueError('second singleton weight zero')
    Binv=inv(B,r)
    A=[[Q(0)]*p for _ in range(p)]
    def fill(col,N):
        q=seriesmul(N,Binv,r)
        for j,x in enumerate(q):A[off+j][col]=x
    # Test columns against powers of local Y rather than global c.
    for k in range(r):
        N=[-tail[k+r-j]/(r-j)if k+r-j<r else Q(0)for j in range(r)]
        fill(off+k,N)
    if odd:
        fill(r,[-b[r]*(a-1)**(r-j)/(r-j)for j in range(r)])
    else:
        d=mid[1];bd=b[r+1];ba=b[r]
        fill(r+1,[-bd*(d-1)**(r-j)/(r-j)for j in range(r)])
        # Extra D(r+1) evaluated on c^r fixes this sole middle-to-middle entry.
        z=(-bd*(d-1)**(r+1)*(d/a)**r-ba*(a-1)**(r+1))/((r+1)*bd*(d-1)**r)
        A[r+1][r]=z
        fill(r,[-ba*(a-1)**(r-j)/(r-j)-bd*z*(d-1)**(r-1-j)for j in range(r)])
    # C(r): the head powers are exactly the consecutive basis coordinates.
    for j in range(r):
        v=powclock(p,mid,j);w=powclock(p,mid,j+1)
        for i in range(p):
            A[i][j]=w[i]/(j+1)-sum((A[i][k]*v[k]for k in range(r,p)),Q(0))
    assert all(not A[i][j]for i in range(p)for j in range(i,p))
    bl=(r,)+(1,)*len(mid)+(r,);ix=[];o=0
    for i,m in enumerate(bl):
        ix.extend((i,o,j)for j in range(m));o+=m
    return tuple(tuple(v)for v in A),b,tuple(ix)

def sparse(p,mid):
    A,b,ix=factory(p,mid)
    return tuple(tuple((j,x)for j,x in enumerate(v)if x)for v in A),tuple((j,x)for j,x in enumerate(b)if x),ix,powclock(p,mid,1)

def check(p,mid):
    A,b,ix=factory(p,mid);r=(p-1)//2 if p%2 else (p-2)//2;n=p+1
    def mult(v,w):return tuple(sum((v[o+j]*w[o+k-j]for j in range(k+1)),Q(0))for bi,o,k in ix)
    def bv(v):return sum(x*y for x,y in zip(b,v))
    def av(v):return tuple(sum(x*y for x,y in zip(row,v))for row in A)
    cv=[powclock(p,mid,j)for j in range(p+2)]
    for j in range(p):assert bv(cv[j])==Q(1,j+1)
    for j in range(r):assert av(cv[j])==tuple(x/(j+1)for x in cv[j+1])
    for k in range(1,r+1):
        for j in range(p):
            e=tuple(Q(i==j)for i in range(p))
            assert bv(mult(cv[k-1],av(e)))==(bv(e)-bv(mult(cv[k],e)))/k
    if p%2==0:assert bv(mult(cv[r],av(cv[r])))==(bv(cv[r])-bv(cv[2*r+1]))/(r+1)
    c=Q((-1)**(r+1),comb(p,r))
    E0=n*bv(cv[p])-1
    if p%2:
        assert E0==(1-2*mid[0])*c
        assert n*(r+1)*bv(mult(cv[r],av(cv[r])))-1==c
        return dict(small=E0,chain=c)
    E10=n*(r+1)*bv(mult(cv[r+1],av(cv[r])))-1
    E20=n*(r+2)*bv(mult(cv[r],av(cv[r+1])))-1
    assert n*(r+1)*(r+2)*bv(mult(cv[r],av(av(cv[r]))))-1==c
    E11=n*(r+1)**2*bv(mult(av(cv[r]),av(cv[r])))-1
    return dict(small=E0,one=E10,oneSmall=E20,chain=c,double=E11)

def terminal_fast(p,mid):
    r=(p-1)//2 if p%2 else (p-2)//2;n=p+1
    c=Q((-1)**(r+1),comb(p,r));a=mid[0]
    if p%2:return dict(small=(1-2*a)*c,chain=c)
    d=mid[1];b=weights(p,mid)
    if not b[-1] or not b[r+1]:raise ValueError('degenerate quadrature')
    e0=(1-Q(n,r+2)*(a+d-2*a*d))*c
    e10=(1-Q(n,r+2)*d)*c;e20=(1-Q(n,r+1)*a)*c
    B0=Q(factorial(r)**2,factorial(2*r+1))
    Ia=(-1)**r*B0*(Q(1,2)-d);Id=(-1)**r*B0*(Q(1,2)-a)
    lam=-a*Ia/(r+1);Da=(a-d)*(a-1)**r;Dd=(d-a)*(d-1)**r
    B=list(reversed(b[-r:]));F=inv([(1-a)*(1-d),2-a-d,Q(1)],r)
    tail=seriesmul(seriesmul(F,F,r),inv(B,r),r)[-1]
    # Cancel b_a's factor Ia before division; this includes d=1/2.
    aa=a**(r+2)*Ia/((r+1)**2*Da)
    dd=lam**2*d**r/(Id*Dd)
    square=aa+dd+lam**2*tail
    e11=2*e10-e0+n*(r+1)**2*square
    return dict(small=e0,one=e10,oneSmall=e20,chain=c,double=e11)

def check_against_solve(p,mid):
    a,*ds=map(lambda v:S.Rational(str(v)),mid);r=(p-1)//2 if p%2 else (p-2)//2
    ext=extmod()
    if p%2:
        A,b,*_=ext.construct(p,a)
    else:
        d=ds[0];s=r+1;A,b,*_=ext.tail_one_split(r,s,a,d);T=S.eye(p);o=r+1
        for i in range(s):
            for j in range(s):T[o+i,o+j]=0
        T[o,o]=1
        for j in range(s-1):
            if not j:T[o+j+1,o]=1
            else:T[o+j+1,o+j]=1
            T[o+j+1,o+j+1]=1-d
        A,b=T*A*T.inv(),b*T.inv()
    aa,bb,ix,cc=sparse(p,mid)
    assert aa==rowmat(A)and bb==rowvec(b),(p,mid)
    assert terminal_fast(p,mid)==check(p,mid),(p,mid)

@cache
def quadrature(nodes):
    """Integrate each local Taylor-coordinate cardinal polynomial."""
    polys=[ppow([-a,Q(1)],m)for a,m in nodes]
    b=[]
    for l,(a,m) in enumerate(nodes):
        P=[Q(1)]
        for j,P0 in enumerate(polys):
            if j!=l:P=pmul(P,P0)
        alpha=inv(shift(P,a,m),m);PP=P;mu=[]
        for j in range(m):
            mu.append(integral(PP));PP=pmul(PP,[-a,Q(1)])
        b.extend(sum((alpha[k-j]*mu[k]for k in range(j,m)),Q(0))for j in range(m))
    return tuple(b)

@cache
def one_factory(p,q,a):
    s=p-q-1;assert q>=1 and s>=0 and s<=q+1 and a not in (0,1)
    ix=tuple((bi,o,k)for bi,o,m in ((0,0,q),(1,q,1),(2,q+1,s))for k in range(m))
    b=quadrature(((Q(0),q),(a,1))+(((Q(1),s),)if s else ()))
    A=[[Q(0)]*p for _ in range(p)]
    if s:
        B=list(reversed(b[-s:]));
        if not B[0]:raise ValueError('top final weight zero')
        Bi=inv(B,s)
    else:Bi=[]
    def fill(col,N):
        for j,x in enumerate(seriesmul(N,Bi,s)):A[q+1+j][col]=x
    for k in range(s):
        fill(q+1+k,[-b[q+1+k+s-j]/(s-j)if k+s-j<s else Q(0)for j in range(s)])
    fill(q,[-b[q]*(a-1)**(s-j)/(s-j)for j in range(s)])
    def cp(k):return tuple(Q(i==k)for i in range(q))+(a**k,)+tuple(Q(comb(k,j)if j<=k else 0)for j in range(s))
    for j in range(q):
        v,w=cp(j),cp(j+1)
        for i in range(p):A[i][j]=w[i]/(j+1)-sum((A[i][k]*v[k]for k in range(q,p)),Q(0))
    assert all(not A[i][j]for i in range(p)for j in range(i,p))
    return tuple(tuple(v)for v in A),b,ix

def one_sparse(p,q,a):
    A,b,ix=one_factory(p,q,a)
    c=tuple(sum(x for x,(_bi,_off,k) in zip(row,ix)if not k)for row in A)
    return tuple(tuple((j,x)for j,x in enumerate(v)if x)for v in A),tuple((j,x)for j,x in enumerate(b)if x),ix,c

def one_check(p,q,a):
    # Independent global polynomial coefficient solve, not local reciprocal formulas.
    s=p-q-1;C=S.zeros(p);e=S.zeros(p,1)
    for o,m,c in ((0,q,0),(q,1,S.Rational(str(a))),(q+1,s,1)):
        if not m:continue
        e[o]=1
        for j in range(m):
            C[o+j,o+j]=c
            if j:C[o+j,o+j-1]=1
    P=S.Matrix.hstack(*[C**k*e for k in range(p)])
    b=S.Matrix([[S.Rational(1,k+1)for k in range(p)]])*P.inv()
    rho=[b*C**k for k in range(s)];rhs=[(b-b*C**(k+1))/(k+1)for k in range(s)];A=S.zeros(p)
    for j in range(q,p):
        ids=list(range(j+1,p))
        if not ids:continue
        M=S.Matrix([[rho[k][i]for i in ids]for k in range(len(ids))]);v=M.inv()*S.Matrix([rhs[k][j]for k in range(len(ids))])
        for i,x in zip(ids,v):A[i,j]=x
    for j in range(q):A[:,j]=P[:,j+1]/(j+1)-A*(P[:,j]-S.eye(p)[:,j])
    assert (not s or b[-1]) and all((rho[k]*A)==rhs[k]for k in range(s))
    assert all(A*P[:,j]==P[:,j+1]/(j+1)for j in range(q))
    A0,b0,ix,_=one_sparse(p,q,a);assert A0==rowmat(A)and b0==rowvec(b)

def main():
    n=0
    for p in range(5,21):
        for v in ('original','centered'):
            mid=clocks(p,v);assert sparse(p,mid)==previous(p,v)
            assert terminal_fast(p,mid)==terminal(p,v)
            n+=1
        for mid in ((Q(1,5),),(Q(3,5),))if p%2 else ((Q(1,5),Q(4,5)),(Q(1,3),Q(1,2)),(Q(7,8),Q(1,8))):
            try:factory(p,mid)
            except ValueError:continue
            check_against_solve(p,mid);n+=1
        print(p,'exact direct formulas match solving and terminal checks',flush=True)
    print('all',n,'equal-block tableaux certified by independent exact comparison')
    for p in range(5,21):
        q=p//2;a=Q(q+1,p+1);one_check(p,q,a)
        if p%2:assert one_sparse(p,q,a)==previous(p,'centered')
        print(p,'unified weighted-mean one-interior tableau exact solve matched')
    for p in range(2,21):one_check(p,p-1,Q(p,p+1))
    print('all no-tail limiting cases p2..20 exact global solve matched')
if __name__=='__main__':main()
