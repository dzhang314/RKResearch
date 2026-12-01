"""A full 20-stage real order-13 witness and exact fixed-data order-14 failure."""
from suffix import start,census_suffix,A,AP,Q,six,live
from pathlib import Path
from functools import cache
from itertools import product,combinations_with_replacement
from math import prod
from hashlib import sha256
import json

def literal(head,completed):
    F,_,_,_,_,old,_,r,_,_,_,_,_,_=head
    Ar,Y,S,W,X,B=completed
    Z,O=F.Z,F.O
    Ar=[a+[Z]*(12-len(a))for a in Ar]
    N=[[r*W[j]*Ar[j][i]/six.nz(W[i])for j in range(12)]for i in range(12)]
    B2=B*B;sig=-B2.derivative()
    tau=[sig(x)for x in X]
    div=six.nz(tau[-1])
    for i,row in enumerate(N):row[-1]+=(B2(X[i])-F.dot(row,tau))/div
    for i,row in enumerate(N):
        v=F.dot(row,tau)-B2(X[i]);assert v.is_finite() and v.contains(0)
    bank=Path(__file__).resolve().parent.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json"
    raw=bank.read_bytes()
    assert sha256(raw).hexdigest()=="4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4"
    dat=json.loads(raw)
    a,b=1-2*r,1-3*r;q=b/six.nz(a)
    def ev(f):
        num,den=f
        return AP([A(n)for n in num])(q)/six.nz(AP([A(n)for n in den])(q))
    T=[[a*ev(d)for d in row]+[Z]*12 for row in dat["A"]]
    DD=[[ev(d)/a**i for d in row]for i,row in enumerate(dat["D"])]
    clocks=[a*ev(c)for c in dat["c"]]
    raw=[u[::-1]for u in N[::-1]]
    cnew=[1-x for x in X[::-1]]
    for x,row in zip(cnew,raw):
        read=[x**(i+1)/(i+1)-F.dot(row,[F.power(v,i)for v in cnew])for i in range(6)]
        T.append([F.dot(read,c)for c in zip(*DD)]+row)
    bw=[old[0],Z,Z,Z,Z,old[1],Z,old[2]]+W[::-1]
    c=clocks+cnew
    assert len(T)==len(bw)==len(c)==20
    assert all(v.is_finite()for row in T for v in row) and all(v.is_finite()for v in bw+c)
    assert all(T[i][j].is_zero()for i in range(20)for j in range(i+1,20))
    assert all((sum(row,Z)-v).contains(0)for row,v in zip(T,c))
    assert sum(live(v)for v in bw)==15
    for k in range(14):assert (F.dot(bw,[F.power(v,k)for v in c])-O/(k+1)).contains(0)
    print("Twenty actual forward DIRK rows, 15 live physical weights, exact scalar rule and genuine restore.")
    return T,bw,c

@cache
def parts(n,m=1):
    return [()]if not n else [(j,*v)for j in range(m,n+1)for v in parts(n-j,j)]

def rooted(T,bw,c):
    col=[];dens=[];sizes=[[]]
    Z,O=A(0),A(1)
    dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
    for n in range(1,14):
        sizes.append([])
        for p in parts(n-1):
            for groups in product(*[combinations_with_replacement(sizes[j],p.count(j))for j in sorted(set(p))]):
                children=tuple(j for g in groups for j in g)
                x=[O]*20
                for j in children:x=[a*b for a,b in zip(x,col[j])]
                d=n*prod(dens[j]for j in children)
                e=d*dot(x,bw)-O
                assert e.is_finite() and e.contains(0),(n,children)
                sizes[n].append(len(dens));dens.append(d)
                col.append([dot(r,x)for r in T]if n<13 else None)
    expect=[1,1,2,4,9,20,48,115,286,719,1842,4766,12486]
    assert [len(a)for a in sizes[1:]]==expect and len(dens)==20299
    print("All 20,299 original rooted conditions through size 13 independently finite-enclosed.")
    c6=[v**6 for v in c]
    e=98*dot(bw,[x*dot(r,c6)for x,r in zip(c6,T)])-O
    assert e>A(Q(18,10**7)) and e<A(Q(2,10**6))
    print("Strict order-14 mixed bush defect: 1.8e-6 < 98 b·[c^6 A(c^6)]−1 < 2.0e-6.")

if __name__=="__main__":
    head=start()
    rooted(*literal(head,census_suffix(head)))
