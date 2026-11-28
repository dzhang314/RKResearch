#!/usr/bin/env python3
"""Exact body release and nonunit-moment reciprocal height check."""
from fractions import Fraction as Q
from itertools import combinations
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


OFF=off
@lru_cache(None)
def divs(n):return tuple(sorted(set((b if k==0 else n//b) for b in range(1,isqrt(n)+1) if n%b==0 for k in (0,1))))

def unit_extension(base):
    p=sorted({(x.denominator,-x.numerator) for x in base}|{(0,1)})
    assert len(p)>=7
    F=[]
    for a,b in p:
        z=[abs(a*d-b*c) for c,d in p if a*d-b*c]
        F.append((a,b,lcm(*(q//OFF(q) for q in z))))
    F.sort(key=lambda v:len(divs(v[-1])))
    R=set()
    for (a,b,A),(c,d,B) in combinations(F[:7],2):
        D=a*d-b*c
        for x in (v*s for v in divs(A) for s in (1,-1)):
            for y in (v*s for v in divs(B) for s in (1,-1)):
                n,e=d*x-b*y,a*y-c*x
                if n%D or e%D:continue
                n//=D;e//=D
                if e<=0 or gcd(n,e)!=1:continue
                if any(OFF(a*n+b*e)!=1 for a,b,_ in F):continue
                R.add(Q(n,e))
    return sorted(R)

COPY=(Q(1,3),Q(1,2),Q(2,3))

def all_bodies():
    for b in (Q(1,6),Q(1,4)):
        pp=roots((Q(0),*COPY,b))
        for q in combinations(unit_extension((Q(0),Q(1),*COPY,b)),3):
            if all(unit(x-y) for x,y in combinations(q,2)) and not I(mul(mul(pp,roots(q)),ypow(3))):
                yield tuple(sorted((*COPY,b,*q)))

@lru_cache(None)
def fact(n):
    assert n>0
    out={}
    for p0 in (2,3):
        while n%p0==0:
            n//=p0;out[p0]=out.get(p0,0)+1
    p=5
    step=2
    while p*p<=n:
        while n%p==0:
            n//=p;out[p]=out.get(p,0)+1
        p+=step;step=6-step
    if n>1:out[n]=out.get(n,0)+1
    return out

@lru_cache(None)
def vs(n):
    out=[1]
    for p,e in fact(n).items():
        out=[q*p**i for q in out for i in range(e+1)]
    return tuple(sorted(out))
def forms(L,T,n,base):
    F=[(1,0,1),(0,1,lcm(off(L.denominator),n*n))]
    V=fact(n)
    for c in base:
        w=1/(1-c); o=L-T-w
        assert unit(w)
        if not o:G=0
        else:
            fs,fd=fact(off(o.numerator)),fact(off(o.denominator))
            G=1
            for p in fs.keys()|V.keys():
                v=V.get(p,0)
                e=max(2*v,fs.get(p,0)-fd.get(p,0)+3*v)
                G*=p**e
        F.append((w.denominator,-w.numerator,G))
    V=[]
    for a,b,M in F:
        if not M:continue
        ts=[abs(a*d-b*c) for c,d,_ in F if a*d-b*c]
        V.append((a,b,M*lcm(*(x//off(x) for x in ts))))
    A=sorted(V,key=lambda t:len(vs(t[-1])))[:7]
    assert len(A)==7
    return F,A

def candidates(F,A):
    Qs=set()
    for (a,b,M),(c,d,N) in combinations(A,2):
        x=a*d-b*c
        sa=[s*u for s in (-1,1) for u in vs(M)]
        sb=[s*u for s in (-1,1) for u in vs(N)]
        for i in sa:
            for j in sb:
                n,e=d*i-b*j,a*j-c*i
                if n%x or e%x:continue
                n//=x;e//=x
                if e<=0 or gcd(n,e)!=1:continue
                if any(not (v:=off(p*n+q*e)) or (M0 and M0%v) for p,q,M0 in F):continue
                Qs.add(Q(n,e))
    return sorted(Qs)


def install(clocks):
    global C,BASE,B0,B,DELTA
    C=tuple(clocks); BASE=(Q(0),*C,Q(1)); B0=roots(BASE[:-1]); B=roots(BASE)
    DELTA={}
    for c in C:
        v=roots(a for a in C if a!=c)
        d=prod(c-a for a in C if a!=c)
        DELTA[c]=-I(mul(mul((Q(0),Q(1)),ypow(3)),v))/(6*c*d)
    assert all(paid(x) for x in DELTA.values()) and all(DELTA.values())
    assert all(sum(a**i*DELTA[a] for a in C)==-I((Q(0),)*i+ypow(3))/6 for i in range(1,9))
    return DELTA

def fifth_pilot_test():
    old=tuple(map(Q,('1/6','1/4','1/3','1/2','2/3')))
    base=(Q(0),*old)
    P=roots(base)
    assert [I(mul(P,ypow(i))) for i in (3,4,5)]==[0,Q(-1,190080),Q(-1,171072)]
    s=Q(8,9)
    cand=[(a,s-a) for a in unit_extension((*base,*(s-b for b in base),s/2))
          if a<s-a and a!=1 and s-a!=1]
    assert cand==[(Q(1,18),Q(5,6))]
    print('unique pair when all five body clocks are kept:',cand[0])

def main():
    fifth_pilot_test()
    Cset=list(all_bodies()); assert len(Cset)==5
    charts=0
    for C1 in Cset:
        D=install(C1)
        P=roots((Q(0),*C1,Q(1)))
        U,V,W=[I(mul(P,ypow(i))) for i in range(3)]
        assert V and not W
        print('body:',", ".join(map(str,C1)),'I(BY)=',V)
        for a,b in combinations(tuple(x for x in C1 if x not in COPY),2):
            V1,V2,V3,V4=(gate(a,b,(Q(0),)*i+(Q(1),)) for i in (1,2,3,4))
            assert V2 and not V3 and not V4
            L=V1/V2
            F,A=forms(L,U/V,off(V.numerator),(Q(0),*C1))
            T=candidates(F,A); TT=set(T)
            assert all(L-a-b not in TT or L-a-b<=b for a,b in combinations(T,2))
            charts+=1
            print('first two:',a,b,'L:',L,'possible individual reciprocals:',len(T),'sum triples: 0')
    assert charts==30

if __name__=='__main__':
    main()
