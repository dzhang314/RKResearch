#!/usr/bin/env python3
"""Complete paid expansion and head checks for 120 fixed pilot pairs."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from sympy import factorint

from functools import lru_cache
from math import factorial, gcd, isqrt, lcm, prod

d,g,k,r,z,u,m=map(Q,("1/18","1/6","1/4","1/3","1/2","2/3","5/6"))
C=(d,g,k,r,z,u,m)
BASE=(Q(0),*C,Q(1))
FAC=factorial(12)

def off(n):
    n=abs(n)
    while (a:=gcd(n,FAC))>1 and n:n//=a
    return n
def paid(a):return off(a.denominator)==1
def unit(a):return paid(a) and off(a.numerator)==1
def smul(a,p):return tuple(a*x for x in p)
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return tuple(c)
def roots(z):
    c=(Q(1),)
    for t in z:c=mul(c,(-t,Q(1)))
    return c
def val(p,t):
    s=Q(0)
    for x in reversed(p):s=t*s+x
    return s
def I(p):return sum(a/Q(i+1) for i,a in enumerate(p))
def J(p):return (Q(0),)+tuple(a/Q(i+1) for i,a in enumerate(p))
def ypow(n):return roots((Q(1),)*n) if n%2==0 else smul(-1,roots((Q(1),)*n))
Y=(Q(1),Q(-1))
def gate(a,b,P_y):
    f=roots(tuple(x for x in BASE[:-1] if x not in (a,b)))
    P_x=[Q(0)]*len(P_y)
    for i,h in enumerate(P_y):
        for j,q in enumerate(ypow(i)):P_x[j]+=h*q
    xi={}
    for x in (a,b):
        R=roots(q for q in BASE[:-1] if q!=x)
        xi[x]=I(mul(R,P_x))/prod(x-q for q in BASE[:-1] if q!=x)
    beta=(xi[b]/DELTA[b]-xi[a]/DELTA[a])/(b-a)
    Jh=[Q(0)]*(len(P_y)+1)
    for i,h in enumerate(J(P_y)):
        for j,q in enumerate(ypow(i)):Jh[j]+=h*q
    q4=I(mul(f,Jh))-I(mul(mul(f,Y),P_x))/4
    assert I(mul(mul(f,Y),P_x))==sum(val(f,x)*(1-x)*xi[x] for x in (a,b))
    qU=-I(mul(f,ypow(5)))/120
    return q4-beta*qU

yp=ypow
COPY=(Q(1,3),Q(1,2),Q(2,3))
X=(Q(0),Q(1))
Y=(Q(1),Q(-1))

@lru_cache(None)
def factor(n):
    r={int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in r.items())==n
    return r
@lru_cache(None)
def divs(n):
    Z=[1]
    for p,e in factor(n).items():
        Z=[a*p**i for a in Z for i in range(e+1)]
    return tuple(sorted(Z))
@lru_cache(65536)
def offI(x):return off(x)

def forms_for(A):
    b=[]
    for a,c,H in A:
        if not H:continue
        t=[abs(a*v-c*u) for u,v,_ in A if a*v-c*u]
        b.append((a,c,H*lcm(*(x//offI(x) for x in t))))
    return sorted(b,key=lambda q:len(divs(q[-1])))[:7]

def extend(A,product_outside=0):
    F=forms_for(A)
    assert len(F)==7
    ans=set(); done=set()
    for (a,b,M),(c,d,N) in combinations(F,2):
        det=a*d-b*c
        for p in divs(M):
            p0=offI(p)
            for q in divs(N):
                if product_outside and product_outside%(p0*offI(q)):continue
                # Reduced denominator normalization fixes one overall sign.
                for v in (q,-q):
                    n,e=d*p-b*v,a*v-c*p
                    if n%det or e%det:continue
                    n//=det;e//=det
                    if e<0:n,e=-n,-e
                    if e<=0 or gcd(n,e)!=1 or (n,e) in done:continue
                    done.add((n,e))
                    pu=1
                    for a0,b0,D in A:
                        h=a0*n+b0*e; su=offI(abs(h))
                        if not su or (D and D%su):break
                        if product_outside:
                            pu*=su
                            if product_outside%pu:break
                    else:ans.add(Q(n,e))
    return sorted(ans)

def aux_body(p,q):
    fixed=(Q(0),*COPY,p,q)
    B0=roots(fixed)
    Z=mul(B0,yp(3)); m0,m1,m2=(-I((Q(0),)*j+Z)/6 for j in range(3))
    H=m0*m2-m1*m1
    if not H:return [],H
    M=off(H.numerator)
    F=[(0,1,1)]+[(x.denominator,-x.numerator,M) for x in fixed]
    A=[]
    for d in extend(F,M):
        if d==1 or (z:=d*m0-m1)==0:continue
        m=(d*m1-m2)/z
        if not paid(m) or m<=d or m==1 or m in fixed:continue
        CC=tuple(sorted((*COPY,p,q,d,m)))
        D=offset(CC)
        assert D[d]*D[m]*val(B0,d)*val(B0,m)*(d-m)**2==H
        if all(map(paid,D.values())):A.append(CC)
    return A,H

def val(p,x):
    r=Q(0)
    for v in reversed(p):r=r*x+v
    return r
def offset(C):
    D={}
    for q in C:
        f=roots(x for x in C if q!=x)
        d=prod(q-x for x in C if q!=x)
        D[q]=-I(mul(mul(X,yp(3)),f))/(6*q*d)
    assert all(sum(q**j*a for q,a in D.items())==-I((Q(0),)*j+yp(3))/6 for j in range(1,9))
    return D

def head_forms(L,T,V,base):
    vv=factor(off(V.numerator))
    A=[(1,0,1),(0,1,lcm(off(L.denominator),off(V.numerator)**2))]
    for c in base:
        y=1-c; tc=1/y; w=L-T-tc
        if not w:M=0
        else:
            nu=factor(off(w.numerator)); dd=factor(off(w.denominator)); gc=factor(off(y.numerator))
            M=1
            for p in nu.keys()|vv.keys()|gc.keys():
                v=vv.get(p,0); c0=gc.get(p,0)
                f=max(2*v,c0,nu.get(p,0)-dd.get(p,0)+max(3*v,2*c0))
                M*=p**f
        A.append((tc.denominator,-tc.numerator,M))
    return A

def scalar(C,h):
    HH=(Q(0),Q(1),*C,*h); assert len(HH)==len(set(HH))==12
    w={x:I(roots(y for y in HH if y!=x))/prod(x-y for y in HH if y!=x) for x in HH}
    assert all(sum(b*x**i for x,b in w.items())==Q(1,i+1) for i in range(12))
    return w


def no_hankel_branch(p,q):
    assert {p,q}=={Q(5,6),Q(2,11)}
    P=roots((Q(0),*COPY,p,q))
    B=mul(P,yp(3))
    m0,m1,m2=(-I((Q(0),)*j+B)/6 for j in range(3))
    assert (m0,m1,m2)==(Q(1,181440),Q(1,2993760),Q(1,49397040))
    assert m0 and m0*m2==m1*m1
    a=m1/m0
    assert a==Q(2,33)
    C=tuple(sorted((*COPY,p,q,a)))
    off0=offset(C)
    errors=tuple((x,off(z.denominator)) for x,z in off0.items() if not paid(z))
    assert errors==((Q(2,33),493),(Q(2,11),43),(Q(1,2),29),(Q(5,6),731))
    print("zero determinant pilot case: unique forced active sixth clock",a,"unpaid offset factors",errors)

def audit(C0):
    D=offset(C0)
    assert all(D.values()) and all(map(paid,D.values()))
    base=(Q(0),*C0)
    B0=roots(base); B=roots((*base,Q(1)))
    U,V,Z=(I(mul(B,yp(i))) for i in range(3)); assert not Z and V
    globals().update(C=C0,BASE=(*base,Q(1)),DELTA=D)
    B0b=tuple(q for q in C0 if q not in COPY)
    out=Counter()
    for a,b in combinations(B0b,2):
        d1,d2,d3,d4=(gate(a,b,(Q(0),)*i+(Q(1),)) for i in (1,2,3,4))
        assert d2 and not d3 and not d4
        L=d1/d2
        cand=extend(head_forms(L,U/V,V,base)); S=set(cand)
        out["first-two charts"]+=1
        out["individual reciprocal possibilities"]+=len(cand)
        for t1,t2 in combinations(cand,2):
            t3=L-t1-t2
            if t3<=t2 or t3 not in S:continue
            out["sum triples"]+=1
            h=tuple(1-1/t for t in (t1,t2,t3))
            w=scalar(C0,h)
            assert all(map(paid,h)) and not paid(w[1])
            assert (t1,t2,t3)==(Q(-15,2),Q(4),Q(18)) and w[1]==Q(37361,2356200)
            print("sum triple:",t1,t2,t3,"unpaid terminal weight:",w[1])
    return out

def main():
    pilots=tuple(map(Q,('1/18,1/6,1/4,5/6,-2/3,2/7,2,2/5,4/9,1/12,3/4,2/11,5/11,3/10,1/5,4/5').split(',')))
    B=set(); N=Counter()
    for p,q in combinations(pilots,2):
        triples,H=aux_body(p,q)
        N["pilot pairs"]+=1
        if not H:
            no_hankel_branch(p,q)
            N["zero determinant"]+=1
        for C in triples:
            if C in B:continue
            B.add(C)
            print("body:",", ".join(map(str,C)))
            N.update(audit(C))
    assert len(B)==11
    assert N=={"pilot pairs":120,"first-two charts":66,
               "individual reciprocal possibilities":885,
               "sum triples":1,"zero determinant":1}
    print("distinct body meshes:",len(B))
    print(dict(N))

if __name__=="__main__":main()
