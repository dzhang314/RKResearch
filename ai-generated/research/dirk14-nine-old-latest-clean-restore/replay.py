"""Exact real quartic old banks with all actual low rooted profiles."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from sympy import CRootOf, Poly, QQ, Rational as Q, cancel, oo, symbols
from core import model, rows, check_head
from poly import add, sub, sc, mul, ev, quot, J, hull, read

A,Z,H=symbols("a z h")
DATA=(
    ("exterior copy", "-2","-6/5",
     14372386875*Z**4-3863683125*Z**3-28858594350*Z**2+2128208510*Z+13037939528,
     ".8082",".8083"),
    ("interior copy", "-1","23/50",
     4523617656250*Z**4+15680454953125*Z**3-12123171774625*Z**2
          -8386056061070*Z-2172380316392,
     "1.0672","1.0673"),
)


def root(entry):
    tag,t,r,P,lo,hi=entry
    f=Poly(P,Z)
    assert f.is_irreducible and f.count_roots(Q(lo),Q(hi))==1
    zz=CRootOf(P,f.count_roots(-oo,Q(lo)))
    K=QQ.algebraic_field(zz)
    o,i,z=K.zero,K.one,K.from_sympy(zz)
    rational=lambda a:K.from_sympy(Q(a))
    nz=lambda v:v!=o
    key=lambda _:0
    f,_=model([A,Z,H],Q(t),Q(r),Q,lambda x:x!=0,abs)
    C,E,G=map(cancel,f)
    L=cancel(Poly(G,H).nth(2)*E-Poly(E,H).nth(2)*G)
    lin=Poly(L.as_numer_denom()[0],H)
    assert lin.degree()==1
    ht=cancel(-lin.nth(0)/lin.nth(1))
    def embed(f):
        p=Poly(f,Z,domain=QQ)
        v=o
        for a in p.all_coeffs():
            v=v*z+K.from_sympy(a)
        return v
    def coeffs(f):
        d={j:embed(c) for j,c in Poly(f,A).terms()}
        return Poly.from_dict(d,A,domain=K)
    m,n=[coeffs(cancel(p.subs(H,ht)).as_numer_denom()[0]) for p in (C,E)]
    g=m.gcd(n).sqf_part()
    assert g.degree()==1
    a=-g.rep.nth(0)/g.rep.nth(1)
    def eva(p):
        return sum((b*a**j[0] for j,b in coeffs(p).rep.terms()),o)
    d=eva(ht.as_numer_denom()[1])
    assert nz(d)
    h=eva(ht.as_numer_denom()[0])/d
    V=[a,z,h]
    t,r=rational(t),rational(r)
    eq,_=model(V,t,r,rational,nz,key)
    assert eq==[o,o,o]
    T=rows(V,t,r,rational,nz,key)
    return tag,K,rational,zz,T


@cache
def parts(n,k=1):
    if not n:
        return [()]
    return [(j,*a)for j in range(k,n+1) for a in parts(n-j,j)]


def spans(A,o):
    A=[r[:]for r in A]
    l=[]
    for j in range(len(A[0])):
        s=next((k for k in range(len(l),len(A)) if A[k][j]!=o),None)
        if s is None:
            continue
        k=len(l)
        A[k],A[s]=A[s],A[k]
        for i in range(k+1,len(A)):
            if A[i][j]==o:
                continue
            d=A[i][j]/A[k][j]
            for u in range(j,len(A[0])):
                A[i][u]-=d*A[k][u]
        l.append(j)
        if len(l)==len(A):
            break
    return len(l)


def validate(entry):
    tag,K,QF,zz,V=root(entry)
    A,c,h,D,T,R,et,er,restore=V
    o,i=K.zero,K.one
    cp=lambda j:[v**j for v in c]
    f=lambda v:[read(a,v)for a in D]
    assert [len(w)for w in A]==list(range(1,10))
    for a,t,u in zip(A,c,h):
        for j in range(6):
            assert read(a,cp(j))==t**(j+1)/(j+1)+u*ev(T[j],t)+(et*u*u if j==5 else o)
        for j in range(3):
            assert read(a,[k*x for k,x in zip(h,cp(j))])==u*ev(R[j],t)+(er*u*u if j==2 else o)
    print(tag+": all 81 actual scalar/marked reads and causal ninth feature pivot")
    copies=(0,5,8)
    assert [j for j,v in enumerate(h)if v==o]==list(copies)
    assert len({t for j,t in enumerate(c) if j not in copies})==6
    assert len(set(c))==8
    B=hull([c[j] for j in copies])
    for j in copies:
        t=c[j]
        vals=lambda p:[sum((p[k]*D[k][u] for k in range(6)),o) for u in range(9)]
        assert vals([t**k for k in range(6)])==[i if u==j else o for u in range(9)]
        assert vals([t**(k+1)/(k+1) for k in range(6)])==A[j]+[o]*(8-j)
    # Numerical success cannot pay equalities here. All scalar and tree
    # values below are exact ANPs in the same specified real field.
    level=[[]];gams=[];actions=[]; err6=[];err7=[]; z7=[]; z8=[]
    for n in range(1,9):
        level.append([])
        for ps in parts(n-1):
            families=[combinations_with_replacement(level[k],ps.count(k))
                      for k in sorted(set(ps))]
            for vv in product(*families):
                ch=[j for s in vv for j in s]
                g=n*prod(gams[j] for j in ch)
                v=[prod((actions[j][k] for j in ch), start=i) for k in range(9)]
                mass=QF(Q(n,g))
                er0=[v0-mass*p for v0,p in zip(v,cp(n-1))]
                dv=f(v)
                if n<=6:
                    assert dv==[o]*(n-1)+[mass]+[o]*(6-n)
                    err6.append(er0)
                if n<=7:
                    assert all(er0[j]==o for j in copies)
                    err7.append(er0)
                if n>=7 and max(ps,default=0)<=6:
                    assert all(er0[j]==o for j in copies)
                    s0=sub([o]*(n-1)+[mass],dv)
                    q0=quot(s0,B)
                    assert all(v0==o for v0 in sub(s0,mul(q0,B)))
                    z8.append(q0+[o]*(5-len(q0)))
                    if n==7:
                        z7.append(q0)
                level[n].append(len(gams));gams.append(g)
                actions.append([read(a,v)for a in A])
    assert len(gams)==200
    assert spans(err6,o)==3 and spans(err7,o)==5
    assert spans(z7,o)==3 and spans(z8,o)==5
    for rho in restore:
        er=[ev(rho,t) for t in c]
        assert spans(err7+[er],o)==5
        rq=quot(rho,B)
        assert all(v==o for v in sub(rho,mul(rq,B)))
        assert spans(z7+[rq+[o]*(4-len(rq))],o)==3
    # The third genuine rank-seven direction does not vanish after both
    # earlier copy primitives. The two restoration directions do.
    Z=next(q for q in map(lambda z:mul(z,B),z7)
           if ev(J(q),c[5])!=o or ev(J(q),c[8])!=o)
    assert all(ev(J(p),c[5])==ev(J(p),c[8])==o for p in restore)
    print(tag+": literal old copies, all 200 old profiles, F6=3 F7=5 Z7=3 and shallow Z8=B P4")
    print(tag+": both actual derivative restoration modes in Z7; primitive test span has codimension one")
    return K,c[8],Z


if __name__=="__main__":
    check_head()
    for entry in DATA:
        validate(entry)
