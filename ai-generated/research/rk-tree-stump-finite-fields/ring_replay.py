"""Exact finite-ring check of recursive reachable row modules."""
from itertools import product
from math import prod
import numpy as np
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form
from replay import trees_through


def weights(A,T,n):
    out, extensions = [], []
    for t in T:
        v=np.ones(len(A),dtype=np.int64)
        for i in t:
            v=v*extensions[i]%n
        out.append(v)
        extensions.append(A@v%n)
    return np.stack(out,axis=1)


def lattice(n,d,rows):
    return hermite_normal_form((n*eye(d)).row_join(Matrix(rows).T)) if len(rows) else n*eye(d)


def contains(H,v):
    v=list(map(int,v))
    for k in range(len(v)-1,-1,-1):
        a,r=divmod(v[k],int(H[k,k]))
        if r:
            return False
        for j in range(k):
            v[j]-=a*int(H[j,k])
    return True


def build(n,p):
    T,sizes=trees_through(p)
    A=np.zeros((1,1),dtype=np.int64)
    result=[]
    for d in range(2,p+1):
        prev=sum(s<d for s in sizes)
        curr=sum(s<=d for s in sizes)
        old=weights(A,T[:curr],n)
        w=len(A)
        # Enumerate the whole former row module using old rows and retain
        # explicit coefficients for each extension vector.
        choices={}
        for a in product(range(n),repeat=w):
            z=tuple(np.array(a)@old[:,:prev]%n)
            choices.setdefault(z,a)
        oldH=lattice(n,prev,old[:,:prev].tolist())
        assert len(choices)==n**prev//int(oldH.det())
        taps=[]
        rows=old.tolist()
        H=lattice(n,curr,rows)
        # Every allowed extension vector contributes its full tree row.
        for z,a in choices.items():
            row=[prod(z[i] for i in t)%n for t in T[:curr]]
            if not contains(H,row):
                taps.append(a)
                rows.append(row)
                H=lattice(n,curr,rows)
        # Independently test every candidate against the final lattice.
        assert all(contains(H,[prod(z[i] for i in t)%n for t in T[:curr]])
                   for z in choices)
        B=np.zeros((w+len(taps),w+len(taps)),dtype=np.int64)
        B[:w,:w]=A
        if taps:
            B[w:,:w]=np.array(taps)
        A=B
        actual=weights(A,T[:curr],n)
        assert lattice(n,curr,actual.tolist())==H
        result.append((d,len(A),len(choices),n**curr//int(H.det())))
    return A,T,result,H


if __name__=="__main__":
    for n in (4,6,8):
        A,T,result,H=build(n,4)
        assert not np.any(np.triu(A))
        # The first few columns are leaf, chain, tall/bushy; reduction
        # mod 2 equates the chain with the bush having two leaves.
        two=T.index((0,))
        bush=T.index((0,0))
        assert all((row[two]-row[bush])%2==0 for row in weights(A,T,n))
        # Check the entire row module at order 3: exactly one parity
        # relation, not an equality, for Z/4 and Z/8 (and Z/6).
        assert result[1][-1]==n**4//2
        assert any(row[two]!=row[bush] for row in weights(A,T,n))
        # Every common-diagonal shift gives the same output row module.
        for g in range(n):
            B=A.copy()
            np.fill_diagonal(B,g)
            assert lattice(n,len(T),weights(B,T,n).tolist())==H
        # An exhaustive set of arbitrary two-stage tableaux, including
        # fully implicit matrices, contributes rows in this same lattice.
        for entries in product(range(n),repeat=4):
            C=np.array(entries).reshape(2,2)
            assert all(contains(H,row) for row in weights(C,T,n))
        print(f"Z/{n}: (order, stages, extension vectors, module size) {result}; {n**4} arbitrary tableaux and all {n} shifts.")
