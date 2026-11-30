#!/usr/bin/env python3
"""Exact rational Cauchy receipts, including explicit cancelled actual pools."""
from fractions import Fraction as F
from collections import Counter

D=list(map(F,[1,-27,225,-825,1485,-1287,429]))
def trim(f):
    f=list(f)
    while f and not f[-1]:f.pop()
    return f
def add(a,b):
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def scale(a,z):
    return trim(x*z for x in a)
def mul(a,b):
    if not a or not b:return []
    q=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):q[i+j]+=x*y
    return trim(q)
def div(a,b):
    assert b
    q=[F(0)]*max(0,len(a)-len(b)+1)
    a=a[:]
    while len(a)>=len(b):
        j=len(a)-len(b)
        c=a[-1]/b[-1]
        q[j]=c
        a=add(a,[F(0)]*j+scale(b,-c))
    return trim(q),a
def exact(a,b):
    q,r=div(a,b)
    assert not r
    return q
def ev(f,x):
    s=F(0)
    for c in reversed(f):s=s*x+c
    return s
def deriv(f):return [i*f[i] for i in range(1,len(f))]
def hull(seq):
    f=[F(1)]
    for v in seq:f=mul(f,[-F(v),F(1)])
    return f
def Laurent(N,D,top):
    assert len(N)<len(D)
    R=D[::-1]
    num=[F(0)]*(len(D)-len(N))+N[::-1]
    tails=[]
    for i in range(top+1):
        v=num[i] if i<len(num) else 0
        tails.append((v-sum(R[j]*tails[i-j] for j in range(1,min(i+1,len(R)))))/R[0])
    return tails

def lobatto():
    G=[F(0)]+D
    assert ev(G,1)==1 and sum(v/F(i+1) for i,v in enumerate(G))==F(1,56)
    H=[F(0)]*(len(G)-1)
    for j in range(1,len(G)):
        for k in range(j):H[j-1-k]+=G[j]/F(k+1)
    num=add(mul([F(-1),F(1)],H),[F(1,56)])
    den=mul([F(-1),F(1)],G)
    assert Laurent(num,den,14)==[F(0)]+[F(1,j+1) for j in range(14)]
    assert ev(num,0)/ev(deriv(den),0)==F(1,56)
    assert ev(num,1)/ev(deriv(den),1)==F(1,56)
    print("Exact scalar Lobatto Cauchy polynomial: endpoint residues 1/56 and all 14 moments.")

def residues(num,den,nodes):
    assert len(den)==len(nodes)+1 and len(nodes)==len(set(nodes))
    assert den==scale(hull(nodes),den[-1])
    terms={}
    rebuilt=[]
    for r in nodes:
        val=ev(num,r)/ev(deriv(den),r)
        assert val
        terms[r]=val
        rebuilt=add(rebuilt,scale(exact(den,[-F(r),F(1)]),val))
    assert rebuilt==num
    return terms
def moments(terms,deg):
    return [sum(v*F(r)**k for r,v in terms.items()) for k in range(deg+1)]

def synthetic_gamma_zero(Gnodes,heads,Sroots):
    G,K,S=hull(Gnodes),hull(heads),hull(Sroots)
    count=Counter(Gnodes+heads)
    for r in Sroots:
        assert count[r]>0
        count[r]-=1
    remaining=[r for r,n in count.items() for _ in range(n)]
    den=exact(mul(G,K),S)
    q=residues([F(-1)],den,remaining)
    v=residues([F(1)],K,heads)
    assert len(q)==11 and len(v)==7 and not any(moments(q,9)) and not any(moments(v,5))
    assert mul(G,scale(K,-1))==scale(mul(S,den),-1)
    assert all(Gv* q.get(r,F(0))+ev(S,r)*v.get(r,F(0))==0
               for r in set(Gnodes+heads) for Gv in [ev(G,r)])
    return q,v

def synthetic_other_fork(Gnodes,Sroots):
    G,S=hull(Gnodes),hull(Sroots)
    roots=sorted(set(Gnodes)&set(Sroots))
    F0=hull(roots)
    g,s=exact(G,F0),exact(S,F0)
    qnodes=list(range(30,41))
    vs=Counter(Sroots)
    for r in roots:vs[r]-=1
    vnodes=[r for r,n in vs.items() for _ in range(n)]+qnodes
    K=hull(qnodes);Vden=mul(s,K)
    Q=residues([F(1)],K,qnodes)
    V=residues(scale(g,-1),Vden,vnodes)
    assert len(V)==14-len(roots) and not any(moments(Q,9)) and not any(moments(V,5))
    for r in set(Gnodes)-set(Sroots):
        assert r not in V and r not in Q and not ev(g,r)
    assert mul(G,Vden)==mul(S,mul(g,K))
    return len(roots),len(V)

if __name__=="__main__":
    lobatto()
    g=[0,2,4,6,8,10,12]
    q,v=synthetic_gamma_zero(g,[3,5,7,9,11,13,15],[0,2,4])
    q2,v2=synthetic_gamma_zero(g,[2,3,5,7,9,11,13],[2,2,4])
    assert 2 not in q2 and 2 in v2
    print("Two exact gamma=0 simple-pole cancellations; a shared double cancellation keeps V but kills Q.")
    results=[synthetic_other_fork(g,s) for s in ([2,-1,-3],[2,2,-1],[2,4,-1],[2,4,6])]
    assert results==[(1,13),(1,13),(2,12),(3,11)]
    print(f"Four independent formal minimum-pool examples, (gcd degree, V poles)={results}; no tableau claim.")
