#!/usr/bin/env python3
"""Exact fifth zero-head moment elimination, with two proof modes."""
from fractions import Fraction as Q
from math import comb
from sys import argv

mode = argv[1]
assert mode in ("fast", "direct")

def trim(p):
    a = list(p)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    r = [0]*max(len(a),len(b))
    for i,c in enumerate(a): r[i] += c
    for i,c in enumerate(b): r[i] += c
    return trim(r)

def sc(a,b): return trim(c*b for c in a)
def sb(a,b): return add(a,sc(b,-1))

def mu(a,b):
    if not a or not b: return ()
    r = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            r[i+j] += u*v
    return trim(r)

def pw(a,n):
    r = (1,)
    for _ in range(n): r = mu(r,a)
    return r

def ev(a,x):
    v = 0
    for c in reversed(a): v = v*x+c
    return v

def divrem(a,b):
    assert b
    r = trim(Q(c) for c in a)
    q = [0]*max(0,len(a)-len(b)+1)
    while len(r)>=len(b):
        i = len(r)-len(b)
        c = r[-1]/b[-1]
        q[i] = c
        r = sb(r,(0,)*i+sc(b,c))
    return trim(q),r

def pdiv(a,b):
    q,r = divrem(a,b)
    assert not r and all(Q(c).denominator==1 for c in q)
    return tuple(int(c) for c in q)

def idiv(a,b):
    assert b and a%b == 0
    return a//b

def gcd(a,b):
    a,b=trim(a),trim(b)
    while b: a,b=b,divrem(a,b)[1]
    return sc(a,1/Q(a[-1])) if a else ()

def determinant(rows, one, mult, sub, div, neg):
    a = [list(row) for row in rows]
    n = len(a)
    s = False
    prev = one
    for k in range(n-1):
        i = next((i for i in range(k,n) if a[i][k]),None)
        if i is None: return sub(one,one)
        if i != k:
            a[k],a[i] = a[i],a[k]
            s = not s
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j] = div(sub(mult(pivot,a[i][j]),mult(a[i][k],a[k][j])),prev)
            a[i][k] = sub(one,one)
        prev = pivot
    return neg(a[-1][-1]) if s else a[-1][-1]

def syl(a,b,zero):
    # Entries in descending z-degree, retaining every general leading slot.
    m,n = len(a)-1,len(b)-1
    return [(zero,)*i+tuple(reversed(a))+(zero,)*(n-1-i) for i in range(n)] \
         + [(zero,)*i+tuple(reversed(b))+(zero,)*(m-1-i) for i in range(m)]

def zs(p,n): return ((),)*n+p
def za(p,q): return tuple(add(p[i] if i<len(p) else (),q[i] if i<len(q) else ())
                          for i in range(max(len(p),len(q))))
def zm(p,a): return tuple(mu(c,a) for c in p)
def zz(a,b):
    r=[()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]=add(r[i+j],mu(x,y))
    return tuple(r)

k=(0,1)
d=(-1,6)
J=lambda m: ((0,Q(1,m+2)),(Q(-1,m+3),),(Q(1,m+4),))
E=[]
for n, c in enumerate((60,420)):
    av=zm(za(zm(zs(J(n+1),1),sc(d,-1)),zm(J(n),k)),(c,))
    bv=zm(za(zm(zs(J(n+2),2),d),zm(zs(J(n+1),1),sc(k,-1))),(c,))
    E.append((av,bv))
E.append((((0,-315),(168,),(-105,)),((),(0,252),(-140,),(90,))))
E=tuple(tuple(tuple(tuple(int(Q(n)) if Q(n).denominator==1 else n for n in c)
                          for c in vec) for vec in pair) for pair in E)
assert all(type(n) is int for pair in E for vec in pair for c in vec for n in c)
def minor(i,j):
    a,b=E[i]; c,d=E[j]
    f=za(zz(a,d),zm(zz(b,c),(-1,)))
    assert f[0]==()
    return trim(f[1:])
D01,D02,D12=(minor(i,j) for i,j in ((0,1),(0,2),(1,2)))
assert [len(f)-1 for f in (D01,D02,D12)]==[6,5,4]
assert [max(map(len,f))-1 for f in (D01,D02,D12)]==[4,3,3]
B=(4477424,-145691840,2061403698,-16573719416,82916197371,-264907717407,
   529839047286,-610200083808,312487308000)
common=mu(mu(pw(k,12),(-1,5)),mu(pw((-7,36),2),B))
extra1=mu(mu(pw((-1,5),2),pw((-1,6),2)),(-2,22,-79,96))
extra2=(-1960,41160,-343821,1429144,-2960064,2449440)
assert gcd(extra1,extra2)==(1,)
for v, fact, bound in ((D02,sc(mu(common,extra1),-24504606000000),38),
                       (D12,sc(mu(common,extra2),7782481350000),34)):
    assert len(fact)-1<=bound
    if mode=="fast":
        for h in range(-bound//2, -bound//2+bound+1):
            mat=syl(tuple(ev(c,h) for c in D01),tuple(ev(c,h) for c in v),0)
            assert determinant(mat,1,lambda a,b:a*b,lambda a,b:a-b,idiv,lambda a:-a)==ev(fact,h)
    else:
        mat=syl(D01,v,())
        assert determinant(mat,(1,),mu,sb,pdiv,lambda a:sc(a,-1))==fact
print("Three true fifth quadrature equations: both exact padded resultant products and their gcd verified.")

assert all(c*(-1)**i>0 for i,c in enumerate(B))
if mode=="fast":
    s=[B,tuple((i+1)*c for i,c in enumerate(B[1:]))]
    while len(s[-1])>1:
        r=sc(divrem(s[-2],s[-1])[1],-1)
        assert r
        # Positive normalization preserves every Sturm sign.
        s.append(sc(r,1/abs(Q(r[-1]))))
    signs=[]
    for h in (Q(0),Q(1,4)):
        vals=[ev(p,h) for p in s]
        assert all(vals)
        signs.append(sum(a*b<0 for a,b in zip(vals,vals[1:])))
    assert len(s)==9 and signs==[4,4] and ev(B,0)>0
else:
    for h in range(64):
        a,b=Q(h,256),Q(1,256)
        p=[sum(c*comb(i,j)*a**(i-j)*b**j for i,c in enumerate(B) if i>=j)
           for j in range(9)]
        assert all(sum(p[j]*Q(comb(i,j),comb(8,j)) for j in range(i+1))>0
                   for i in range(9))
print("The degree-eight residual is positive on (-infinity,1/4].")
for k0, want in ((Q(1,5),(-1,1)),(Q(7,36),(Q(49,36),Q(-7,3),1))):
    zpoly=lambda f:trim(ev(c,k0) for c in f)
    g=gcd(gcd(zpoly(D01),zpoly(D02)),zpoly(D12))
    assert g==want
    u=k0/(6*k0-1)
    assert g==pw((-u,1),len(g)-1)
print("Both exceptional fifth fibres retain only the existing third label.")
