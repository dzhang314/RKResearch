"""Two true proper old repeats and a clean singleton before a P4 copy."""
from fractions import Fraction
from functools import reduce
from operator import mul

import sympy as S
from sympy.polys.rings import ring

K=S.QQ.algebraic_field(S.sqrt(15))
Z,O=K.zero,K.one
R,X=ring("X",K)


def q(i,j=1):return K.from_sympy(S.Rational(i,j))
def power(x,j):return x**j if j else O
def dot(x,y):return sum((u*v for u,v in zip(x,y)),Z)
def prod(v):return reduce(mul,v,R.one)


def val(p,x):
    return sum((v*power(x,j)for (j,),v in p.items()),Z)


def J(p,x):
    return sum((v*x**(j+1)/(j+1)for (j,),v in p.items()),Z)


def cards(x):
    return [prod(X-y for j,y in enumerate(x)if i!=j)/
            dotprod(z-y for j,y in enumerate(x)if i!=j)for i,z in enumerate(x)]


def dotprod(v):return reduce(mul,v,O)


def row(ns,x,h,T):
    return [J(c,x)+h*(c.get((2,),Z)+c.get((3,),Z)*T) for c in cards(ns)]


def solve(m,b):
    w=[list(c)+[r]for c,r in zip(m,b)]
    n=len(w)
    for j in range(n):
        k=next(i for i in range(j,n)if w[i][j])
        w[j],w[k]=w[k],w[j]
        u=w[j][j];w[j]=[v/u for v in w[j]]
        for i in range(n):
            if i!=j:
                u=w[i][j]
                w[i]=[v-u*t for v,t in zip(w[i],w[j])]
    return [r[-1]for r in w]


def rank(m):
    w=[]
    for r in m:
        v=list(r)
        for j,s in w:
            u=v[j]
            v=[a-u*b for a,b in zip(v,s)]
        if any(v):
            j=next(j for j,u in enumerate(v) if u)
            w.append((j,[r/v[j]for r in v]))
    return len(w)


def named():
    e=K.from_sympy(S.sqrt(15))
    l,r,s=(5-e)/10,(5+e)/10,q(1,2)
    nodes=[Z,l,r,s]
    lr=row([Z,l],l,Z,Z)
    hl=l**3/6
    sr=row(nodes,s,Z,Z)
    assert sr[1] and sr[2]
    hr=-sr[1]*hl/sr[2]
    assert hr
    rr=row([Z,l,r],r,hr,Z)
    assert dot(rr,[Z,l*l,r*r])-r**3/3==hr
    T=R.from_dict({(0,):q(3,2)*l+(l/(l-r))*
                    ((dot(rr,[Z,l**3,r**3])-r**4/4)/hr-q(3,2)*l),
                   (1,):((dot(rr,[Z,l**3,r**3])-r**4/4)/hr-q(3,2)*l)/(r-l)})
    s0=l/2
    sr0=(rr[1]*hl+rr[2]*hr)/hr
    R0=R.from_dict({(0,):s0-l*(sr0-s0)/(r-l),(1,):(sr0-s0)/(r-l)})
    assert dot(sr,[Z,hl,hr,Z])==Z

    hll,hrr=2*hl,2*hr
    dl,dr=hll-hl,hrr-hr
    a4=row(nodes,l,hll,val(T,l))
    free=(hll*val(R0,l)-a4[1]*hl-a4[2]*hr)/dl
    a4=[a4[0],a4[1]-free,a4[2],a4[3],free]
    c=[*nodes,l,r,O]
    h=[Z,hl,hr,Z,hll,hrr,Z]
    a0=[[Z],lr,rr,sr,a4]
    S0=[dot(w,[x*y for x,y in zip(c,h)])for w in a0]
    wg=[J(p,O)for p in cards(nodes)]
    oldlast=[wg[0],wg[1]*hll/dl,wg[2]*hrr/dr,wg[3],
             -wg[1]*hl/dl,-wg[2]*hr/dr,Z]
    assert all(wg[1:]) and oldlast[5]
    assert dot(oldlast,h)==Z
    assert all(dot(oldlast,[power(x,j)for x in c])==O/(j+1)for j in range(6))
    want=-dot(oldlast[:5],S0)/oldlast[5]
    a5=row(nodes,r,hrr,val(T,r))
    H1=hrr*val(R0,r)-a5[1]*hl-a5[2]*hr
    H2=want-a5[1]*l*hl-a5[2]*r*hr
    sl,sr0=solve([[dl,dr],[l*dl,r*dr]],[H1,H2])
    a5=[a5[0],a5[1]-sl,a5[2]-sr0,a5[3],sl,sr0]
    A=[*a0,a5,oldlast]
    for i,(w,x,hx) in enumerate(zip(A,c,h)):
        assert len(w)==i+1
        for j in range(4):
            target=x**(j+1)/(j+1)+hx*(O if j==2 else val(T,x) if j==3 else Z)
            assert dot(w,[power(z,j)for z in c])==target
        assert dot(w,h)==hx*val(R0,x)
    q4=[dot(w,[x**4 for x in c])-z**5/5 for w,z in zip(A,c)]
    r1=[dot(w,[x*h for x,h in zip(c,h)])for w in A]
    assert dot(oldlast,q4)==dot(oldlast,r1)==Z
    feat=[[power(x,j)for j in range(5)]+[v,x*v]for x,v in zip(c,h)]
    assert rank(feat)==7
    dec=lambda v: R.from_dict({(j,):u for j,u in enumerate(solve(feat,v)[:5])})
    for j in range(7):
        e0=[O if j==i else Z for i in range(7)]
        d=dec(e0)
        assert val(d,Z)==e0[0] and val(d,O)==e0[-1]
        assert J(d,O)==oldlast[j]
    return c,h,A,dec


def trees(maximum):
    by=[[],[()]]
    n={():1}
    for size in range(2,maximum+1):
        ts=[t for row in by for t in row]
        def add(k,start):
            if not k:yield ()
            for j in range(start,len(ts)):
                t=ts[j]
                if n[t]<=k:
                    for v in add(k-n[t],j):
                        yield (t,*v)
        vals=list(add(size-1,0));by.append(vals)
        n.update({t:size for t in vals})
    return by,n


def build():
    c,h,A,D=named()
    by,sz=trees(7)
    assert [len(p)for p in by[1:]]==[1,1,2,4,9,20,48]
    one=[O]*7
    v={():one};p={():Fraction(1)}
    rs=[]
    for i in range(1,8):
        for t in by[i]:
            if t:
                u=one.copy();s=Fraction(1)
                for j in t:
                    u=[a*dot(row,v[j])for a,row in zip(u,A)]
                    s*=p[j]/sz[j]
                v[t],p[t]=u,s
            f=X**(i-1)*K.convert(p[t])
            assert v[t][0]==val(f,Z) and v[t][-1]==val(f,O)
            d=f-D(v[t])
            if i<=5: assert not d
            rs.append([d.get((j,),Z)for j in range(7)])
        if i>=5: print("Through size",i,"pure decoder residual rank",rank(rs))
    print("85 actual old rooted profiles pure on both copies; D4 exact through five.")
    print("Two physical proper repeats nonflat, clean singleton, all two-copy identities live.")
    Q=[dot(w,[x**4 for x in c])-z**5/5 for w,z in zip(A,c)]
    S0=[dot(w,[x*g for x,g in zip(c,h)])for w in A]
    u,v=D(Q),D(S0)
    prim=lambda f:R.from_dict({(j+1,):a/(j+1)for (j,),a in f.items()})
    B=X*(X-1)
    const,rem=divmod(u*prim(v)-v*prim(u),B**4)
    assert not rem and const.degree()==0 and const.get((0,),Z)
    print("Two low restore primitives span B^2 P1; no one-donor ordinary pure restore off copies.")


if __name__=="__main__":
    build()
