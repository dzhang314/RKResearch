#!/usr/bin/env python3
"""Exact arithmetic for the live-origin, no-earlier-unit quintic chart."""
import sympy as s
T,X,a,b,u,v,w,p,q=s.symbols("T X a b u v w p q")
J=T**5+u*T**4+v*T**3+w*T**2+p*T+q
sol=s.solve([s.integrate(T**i*J,(T,0,1)) for i in (1,2)],(p,q))
J=s.expand(J.subs(sol))
JX=s.expand(J.subs(T,X/a)*a**5)
R=[]
for i in (0,1):
    rr=s.Poly(JX,X)
    R.append(s.cancel(sum(c*((1-b**(k+i+1))/(k+i+1)-(1-b**(k+i+2))/(k+i+2)) for (k,),c in rr.terms())/(b-1)**2))
M=s.Matrix([[r.coeff(var) for var in (u,v,w)] for r in [s.expand(z) for z in R]])
N=s.Matrix([s.expand(r).subs({u:0,v:0,w:0}) for r in R])

from flint import (fmpq, fmpq_mpoly_ctx, fmpq_poly, fmpz_mod_poly_ctx,
                   fq_default_ctx, fq_default_poly_ctx)
from itertools import combinations

RC=fmpq_mpoly_ctx.get(("a","b","t"))
A,B,Tparam=RC.gens()
Zer,One=RC.constant(0),RC.constant(1)
def cv(q):
    return RC.from_dict({I:fmpq(str(c)) for I,c in s.Poly(q,a,b,domain=s.QQ).terms() for I in [I+(0,)]})

BB=[[cv(M[i,j]) for j in range(3)] for i in range(2)]
CC=[cv(n) for n in N]
Js=s.expand(JX)
coeffs=[[cv(Js.coeff(X,i).subs({u:0,v:0,w:0}))]
        +[cv(Js.coeff(X,i).coeff(t)) for t in (u,v,w)] for i in range(6)]

def bdeg(f):return f.degrees()[1]
def adeg(f):return f.degrees()[0]
def det2(i,j):
    return BB[0][i]*BB[1][j]-BB[1][i]*BB[0][j]

def remove(f,guards):
    """Remove only factors proved nonzero in the chart under test."""
    assert f
    for g in guards:
        assert g and g.degrees()!=(0,0,0)
        while f % g==0:f//=g
    assert f
    return f

def associates(f,g):
    assert f and g and f%g==0 and (f//g).degrees()==(0,0,0)

cuts={(i,j):remove(det2(i,j),(A,B-1)) for i,j in combinations(range(3),2)}
assert [cuts[I].degrees() for I in ((0,1),(0,2),(1,2))]==[(6,6,0),(5,5,0),(4,4,0)]

def det(Q):
    Q=[r[:] for r in Q]
    n=len(Q)
    prev,sgn=One,1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if Q[i][k]),None)
        if pivot is None:return Zer
        if pivot!=k:
            Q[k],Q[pivot]=Q[pivot],Q[k]
            sgn=-sgn
        p=Q[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                r=p*Q[i][j]-Q[i][k]*Q[k][j]
                assert r%prev==0
                Q[i][j]=r//prev
            Q[i][k]=Zer
        prev=p
    return sgn*Q[-1][-1]

def pencil(i,j):
    free=3-i-j
    D=det2(i,j)
    r=[-CC[k]-Tparam*BB[k][free] for k in (0,1)]
    coeff=[Zer]*3
    coeff[free]=D*Tparam
    coeff[i]=r[0]*BB[1][j]-r[1]*BB[0][j]
    coeff[j]=BB[0][i]*r[1]-BB[1][i]*r[0]
    J=[D*Q[0]+sum(x*y for x,y in zip(Q[1:],coeff)) for Q in coeffs]
    assert J[5]==D
    F=[Zer]*8
    for k,x in enumerate(J):
        for l,y in enumerate((A*B,-A-B,One)):F[k+l]+=x*y
    G=[[sum(q/((k+r+t+2)*(k+r+t+3)) for k,q in enumerate(F))
        for t in (0,1)] for r in range(6)]
    def split(z):
        W=[Zer,Zer]
        for (ia,ib,it),c in z.terms():
            assert it<=1
            W[it]+=c*A**ia*B**ib
        return W
    L=[[split(x)[0] for x in row]+[split(x)[1] for x in row] for row in G]
    minors=[remove(det([L[k] for k in K]),(A,B-1,cuts[(i,j)]))
            for K in combinations(range(6),4)]
    assert all(x.degrees()[2]==0 for x in minors)
    return G,minors

D0=cuts[(1,2)]
G,Mins=pencil(1,2)
assert all(z.degrees()==(20,20,0) for z in Mins)
R=[Mins[0].resultant(Mins[k],"b") for k in (1,4)]
assert [adeg(x) for x in R]==[650,651]
Q6=[-2401,11662,-21168,16324,-3220,-1680,480]
P6=[490,-1680,2310,-1624,615,-120,10]
to_a=lambda L:sum(c*A**i for i,c in enumerate(L))
associates(R[0].gcd(R[1]),(A-1)**16*A**20*(10*A-7)*to_a(Q6)*to_a(P6)**2)
print("generic pivot: 15 bidegree-(20,20) minors; exact projection degrees 650, 651; gcd verified",flush=True)

Rq=[cuts[k].resultant(D0,"b") for k in ((0,1),(0,2))]
assert [adeg(x) for x in Rq]==[16,12]
Rg=Rq[0].gcd(Rq[1])
Rrhs=[D0.resultant(remove(BB[0][j]*CC[1]-BB[1][j]*CC[0],(A,B-1)),"b")
      for j in range(3)]
assert [adeg(x) for x in Rrhs]==[24,20,16]
for z in Rrhs:Rg=Rg.gcd(z)
associates(Rg,(A-1)**4)
for i,j in ((0,1),(0,2)):
    _,minors=pencil(i,j)
    P=[D0.resultant(m,"b") for m in minors[:6]]
    Q=P[0]
    for z in P[1:]:Q=Q.gcd(z)
    associates(Q,(A-1)**8)
    print(f"exceptional pivot {(i,j)}: six exact projection resultants; gcd verified",flush=True)
print("consistent reflected rank drop: exact projection gcd verified",flush=True)

AP=fmpq_poly([0,1])
P1=fmpq_poly([1])
P0=fmpq_poly([])
def trim(L):
    while L and not L[-1]:L.pop()
    return L
def invert(q):
    g,k,_=q.xgcd(F)
    assert g==1
    return k
def gcdp(A,B):
    while B:
        r=A[:]
        b=invert(B[-1])
        while len(r)>=len(B):
            j=len(r)-len(B)
            x=(r[-1]*b)%F
            for i,y in enumerate(B):r[i+j]=(r[i+j]-x*y)%F
            trim(r)
        A,B=B,r
    if A:
        a=invert(A[-1])
        A=[(x*a)%F for x in A]
    return A
def coeffs_b(P):
    if not P:return []
    Q=[P0]*(P.degrees()[1]+1)
    for (i,j,k),c in P.terms():
        assert k==0
        Q[j]=(Q[j]+c*powA[i])%F
    return trim(Q)
def at_ab(P):
    if not P:return []
    Q=[P0]*(P.degrees()[2]+1)
    for (i,j,k),c in P.terms():Q[k]=(Q[k]+c*powA[i]*powB[j])%F
    return trim(Q)
def addp(A,B):
    Q=[P0]*max(len(A),len(B))
    for i,y in enumerate(A):Q[i]=y
    for i,y in enumerate(B):Q[i]=(Q[i]+y)%F
    return trim(Q)
def mulp(A,B):
    if not(A and B):return []
    Q=[P0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):Q[i+j]=(Q[i+j]+x*y)%F
    return trim(Q)
def evalp(A,x):
    y=P0
    for q in reversed(A):y=(x*y+q)%F
    return y

FIELDS=[
 ([-7,10],[fmpq(3,10)]),
 (Q6,[fmpq(-25618,535),fmpq(685208,3745),fmpq(-6088622,26215),
       fmpq(441806,5243),fmpq(122616,5243),fmpq(-337776,36701)]),
 (P6,[1])]
for L,B0 in FIELDS:
    F=fmpq_poly(L)/L[-1]
    ff=F.factor()[1]
    assert len(ff)==1 and ff[0][0].degree()==F.degree() and ff[0][1]==1
    Y0=fmpq_poly(B0)%F
    powA,powB=[P1],[P1]
    for _ in range(80):
        powA.append((powA[-1]*AP)%F)
        powB.append((powB[-1]*Y0)%F)
    pols=[coeffs_b(z) for z in Mins]
    assert all(evalp(q,Y0)==0 for q in pols)

    # Exact residue-field certificate for degree <= 1 of the characteristic-zero gcd.
    p=10000000141
    def mod(c):
        assert int(c.q)%p
        return int(c.p)*pow(int(c.q),-1,p)%p
    RR=fmpz_mod_poly_ctx(p)
    FF=RR([mod(x) for x in F.coeffs()])
    assert FF.degree()==F.degree() and FF.gcd(FF.derivative())==1
    fac=FF.factor()[1][0][0]
    FC=fq_default_ctx(modulus=fac)
    QC=fq_default_poly_ctx(FC)
    root=FC.gen()
    def cv0(P):return sum((mod(c)*root**i for i,c in enumerate(P.coeffs())),FC.zero())
    tests=[QC([cv0(z) for z in C]) for C in pols]
    assert tests[0].degree()==20
    common=tests[0]
    for Q in tests[1:]:common=common.gcd(Q)
    assert common==QC([-cv0(Y0),FC.one()])

    if Y0==P1:
        assert L==P6
        print("P6 fibre: unique b=1 (inadmissible)",flush=True)
        continue
    assert at_ab(det2(1,2))
    matrix=[[at_ab(x) for x in row] for row in G]
    minors=[]
    for i,j in combinations(range(6),2):
        Z=addp(mulp(matrix[i][0],matrix[j][1]),[-x for x in mulp(matrix[j][0],matrix[i][1])])
        minors=gcdp(minors,Z)
    assert minors==[P1]
    print(("rational" if F.degree()==1 else "Q6")+" fibre: unique b; actual parameter-pencil gcd 1",flush=True)

print("live-origin no-earlier-unit v=2 moving chart excluded")
