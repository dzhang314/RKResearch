from fractions import Fraction as Q
from math import prod

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def pol(x):
    a=[Q(1)]
    for d in x:a=mul(a,[-d,Q(1)])
    return a
def val(p,x):
    return sum(v*x**i for i,v in enumerate(p))
def I(p):
    return sum(v/(i+1) for i,v in enumerate(p))
def card(c,i):
    p=pol(c[:i]+c[i+1:])
    return [u/val(p,c[i]) for u in p]

old=[Q(0),Q(-5,7),Q(3,19),Q(8,11),Q(7,5),Q(-2,7),Q(1,3),Q(10,9),Q(1)]
raw=[Q(-1,4),Q(5,9),Q(11,8),Q(1)]
nodes=old+raw[:3]
weights=[I(card(nodes,i)) for i in range(len(nodes))]
A=weights[:9]+weights[9:]+[Q(4,17)]
A[8]-=A[-1]
assert A[8]*A[-1]!=0
pts=old+raw
sq=lambda p:sum(b*val(p,c) for b,c in zip(A,pts))
for j in range(12):
    assert sq([Q(0)]*j+[Q(1)])==Q(1,j+1)
Pstar=pol(old[:-1]); K=mul(Pstar,[Q(-1),Q(1)])
for i in range(3):
    kap=card(raw,i)
    v=val(K,raw[i])/(raw[i]-1)
    assert I(mul(kap,Pstar))/A[9+i]==v
print("two independently nonzero unit weights and exact nonterminal dark cardinals")
for j in (1,3):
    T=[1-c for c in raw[:3]]
    t=[None]*3
    for i in range(3):
        p=card(T,i)
        t[i]=p[j-1]/T[i]
    m=lambda k:sum(v*d**k for v,d in zip(t,T))
    assert [m(k) for k in (1,2,3)]==[Q(i==j) for i in (1,2,3)]
    D=lambda k:-m(k-1)
    if j==3:assert D(1)!=0 and m(3)==prod(T)*m(0)
    assert all(D(k+1)==-m(k) for k in range(1,6))
print("two signed distinct raw moment exits; three-clock first-read guard")
q=pol(old[1:5]);p=mul([Q(0),Q(1),Q(-1)],mul(q,q))
assert I(p)>0 and I(mul([Q(1),Q(-1)],p))>0
print("strictly positive continuous dark Gram tests")
