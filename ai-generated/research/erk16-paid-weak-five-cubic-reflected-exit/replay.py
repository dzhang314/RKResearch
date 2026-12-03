#!/usr/bin/env python3
"""Paid simultaneous opposite-stop projected norm test modulo the exact gcd."""
from hashlib import sha256
from math import factorial, gcd
from functools import reduce
from pathlib import Path
from runpy import run_path

import sympy as sp

D=Path(__file__).resolve().parent
base=run_path(str(D/"norms.py"))
packet=base["CASES"][1]
expected_G=3898941773423140630574936894149000739908574633494589410856474978659800957432778268933722392045327899375888394970363470511987665716447084216705259323707539171629989062343
P=base["norm_polynomials"](packet,[(1,0),(0,1),(1,1),(1,-1)])
G=base["resultants"](P)
assert G==expected_G
small=[]
m=G
for p in range(2,121):
    if m%p==0:
        small.append(p)
        while m%p==0:
            m//=p
assert gcd(m,factorial(120))==1
print("paid first-stop gcd small prime factors",small,"remaining digits",len(str(m)),flush=True)
J,S=packet[3:5]
assert len(S)==len(J)+1
X=sp.Symbol("X")
JP=sum(c*X**i for i,c in enumerate(J))
SP=sum(c*X**i for i,c in enumerate(S))
assert sp.expand(JP.subs(X,1-X)-JP)==0
assert sp.expand(SP.subs(X,1-X)+SP)==0
assert gcd(S[-1],m)==1
n=len(S)-1

def determinant_bareiss(M):
    A=[r[:] for r in M]
    e=1
    previous=1
    for i in range(len(A)-1):
        k=next((k for k in range(i,len(A)) if A[k][i]),None)
        if k is None:
            return 0
        if k!=i:
            A[k],A[i]=A[i],A[k]
            e=-e
        pivot=A[i][i]
        for k in range(i+1,len(A)):
            for j in range(i+1,len(A)):
                A[k][j],r=divmod(pivot*A[k][j]-A[k][i]*A[i][j],previous)
                assert r==0
        previous=pivot
    return e*A[-1][-1]

def norm_at(Q,mu,mod):
    scale=pow(S[-1],-1,mod)
    # Monic polynomial S(a)+mu*J(a), normalized by its fixed leading term.
    d=[(S[i]+mu*J[i])*scale%mod for i in range(n)]
    def advance(c):
        return [(-c[-1]*d[0])%mod]+[(a-c[-1]*b)%mod for a,b in zip(c[:-1],d[1:])]
    c=[0]*n
    for q in reversed(Q):
        c=advance(c)
        c[0]=(c[0]+q)%mod
    powers=[c]
    for i in range(1,n):
        powers.append(advance(powers[-1]))
    f=determinant_bareiss([list(v) for v in zip(*powers)]) % mod
    return f*pow(S[-1],len(Q)-1,mod)%mod

def trim(F):
    while F and F[-1]==0:
        F.pop()
    return F

class Split(Exception):
    pass

def euclidean(A,B,mod):
    A=trim([a%mod for a in A])
    B=trim([b%mod for b in B])
    while B:
        c=gcd(B[-1],mod)
        if c!=1:
            assert 1<c<mod
            raise Split(c)
        bi=pow(B[-1],-1,mod)
        end=len(B)-1
        while len(A)>=len(B):
            d=(A[-1]*bi)%mod
            e=len(A)-len(B)
            for i in range(end):
                A[e+i]=(A[e+i]-d*B[i])%mod
            A.pop()
            trim(A)
        A,B = B,A
    if not A:
        return A
    c=gcd(A[-1],mod)
    if c!=1:
        assert 1<c<mod
        raise Split(c)
    r=pow(A[-1],-1,mod)
    return [a*r%mod for a in A]

def check(F,mod):
    try:
        g=[]
        for f in F:
            g=euclidean(g,f,mod)
            if g==[1]:
                print("all prime divisors of this modulus excluded, digits",len(str(mod)),
                      "modulus",mod,flush=True)
                return []
        print("remaining modulus",mod,"common degree",len(g)-1,"common polynomial",g,flush=True)
        return [mod]
    except Split as e:
        d=e.args[0]
        return check(F,d)+check(F,mod//d)

F=[]
for i,q in enumerate(P):
    values=[norm_at(q,a,m) for a in range(len(q))]
    f=base["interpolate"](values,m)
    assert base["ev"](f,len(q)+2,m)==norm_at(q,len(q)+2,m)
    F.extend([f, [a if j%2==0 else -a%m for j,a in enumerate(f)]])
    print("reflected pair",i,"projected polynomial degree bound",len(f)-1,
          "residue coefficient SHA256",sha256(str(f).encode("ascii")).hexdigest(),flush=True)

rest=check(F,m)
print("remaining large moduli",rest,"small primes not entered",small,flush=True)
assert rest==[] and small==[17]
p=17
over17=[sp.Poly.from_list(Q[::-1],X,modulus=p) for Q in P]
G17=reduce(sp.gcd,over17)
assert G17==sp.Poly(X-4,X,modulus=p)
J4=base["ev"](J,4,p)
S4=base["ev"](S,4,p)
assert J4==-2%p and S4==2
assert ((-S4*pow(J4,-1,p))*2)%p!=0
print("at 17: common first-stop polynomial X-4; opposite pencil parameters 1 and -1")
print("OK: no weak-five cubic with both genuine nonzero outer reads in any 16!-paid field")
