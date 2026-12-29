"""Exact independent replay: bounded-degree normal-tree universal tableaux.

Uses NumPy only for integer field table operations, never floating point.
"""
from collections import Counter
from functools import cache
import numpy as np


class Field:
    def __init__(self, q):
        self.q = q
        self.binary = q in (2, 4, 8)
        polynomial = {2: 0b11, 4: 0b111, 8: 0b1011}.get(q)

        def times(a, b):
            if not self.binary:
                return a * b % q
            z = 0
            while b:
                if b & 1:
                    z ^= a
                b >>= 1
                a <<= 1
                if a & q:
                    a ^= polynomial
            return z

        self.mul = np.array([[times(a, b) for b in range(q)]
                             for a in range(q)], dtype=np.int64)
        self.add = np.array([[(a ^ b) if self.binary else (a+b) % q
                             for b in range(q)] for a in range(q)], dtype=np.int64)
        self.neg = np.array([next(b for b in range(q) if self.add[a,b]==0)
                             for a in range(q)])
        self.inv = np.array([0]+[next(b for b in range(q) if self.mul[a,b]==1)
                                  for a in range(1,q)])
        for a in range(q):
            z = 1
            for _ in range(q):
                z = self.mul[z,a]
            assert z == a

    def sub(self, a, b):
        return self.add[a, self.neg[b]]

    def dot(self, A, v):
        if self.binary:
            return np.bitwise_xor.reduce(self.mul[A, v], axis=1)
        return (A @ v) % self.q

    def power(self, a, n):
        z = 1
        for _ in range(n):
            z = self.mul[a,z]
        return z

    def inverse(self, M):
        n = len(M)
        V = np.concatenate((M.copy(), np.eye(n, dtype=np.int64)), axis=1)
        for j in range(n):
            pivots = np.flatnonzero(V[j:,j])
            assert len(pivots), ("singular", j, n)
            i = j + pivots[0]
            V[[i,j]] = V[[j,i]]
            V[j] = self.mul[V[j], self.inv[V[j,j]]]
            c = V[:,j].copy()
            c[j] = 0
            V = self.sub(V, self.mul[c[:,None], V[j]])
        assert np.array_equal(V[:,:n], np.eye(n, dtype=np.int64))
        return V[:,n:]


def trees_through(p):
    # Canonical nested tuples ordered by size and then recursively by ID.
    trees = [()]
    sizes = [1]
    for n in range(2,p+1):
        old = len(trees)
        def multisets(total, least):
            if total == 0:
                yield ()
            else:
                for i in range(least,old):
                    if sizes[i] > total:
                        break
                    for tail in multisets(total-sizes[i], i):
                        yield (i,)+tail
        for t in multisets(n-1,0):
            trees.append(t)
            sizes.append(n)
    return trees, sizes


def normalization(T, q):
    index = {t:i for i,t in enumerate(T)}
    normal = []
    for t in T:
        c = Counter(normal[i] for i in t)
        u = tuple(i for i,m in sorted(c.items())
                  for _ in range(1+(m-1)%(q-1)))
        normal.append(index[u])
    assert all(normal[i] == i for i in normal)
    return normal


def weights(F,A,T):
    # A is allowed to be implicit: each child's order is strictly lower.
    output = []
    extensions = []
    for t in T:
        v = np.ones(len(A), dtype=np.int64)
        for i in t:
            v = F.mul[v, extensions[i]]
        output.append(v)
        extensions.append(F.dot(A,v))
    return np.stack(output, axis=1)


def extend_basis(F, rows, v):
    v = v.copy()
    for j,u in rows:
        v = F.sub(v,F.mul[v[j],u])
    pivots = np.flatnonzero(v)
    if len(pivots):
        j = int(pivots[0])
        rows.append((j,F.mul[v,F.inv[v[j]]]))
        return True
    return False


def universal(F,p,extra):
    q = F.q
    T, sizes = trees_through(p+extra)
    normal = normalization(T,q)
    N = [i for i in range(len(T)) if sizes[i]<=p and normal[i]==i]
    index = {i:k for k,i in enumerate(N)}
    normal_trees = [tuple(index[u] for u in T[i]) for i in N]
    A = np.zeros((1,1),dtype=np.int64)
    for d in range(2,p+1):
        prev = sum(sizes[i]<d for i in N)
        curr = sum(sizes[i]<=d for i in N)
        assert len(A)==prev
        old = weights(F,A,normal_trees[:curr])
        inverse = F.inverse(old[:,:prev].T)
        basis = []
        for row in old:
            assert extend_basis(F,basis,row)
        taps = []
        # Weighted lower-set grid: point coordinates are field labels
        # given by the multiplicities of a normal tree's children.
        for t in normal_trees[:curr]:
            z = np.zeros(prev,dtype=np.int64)
            for i in t:
                z[i] += 1
            row = np.ones(curr,dtype=np.int64)
            for j,u in enumerate(normal_trees[:curr]):
                for i in u:
                    row[j] = F.mul[row[j],z[i]]
            if extend_basis(F,basis,row):
                taps.append(F.dot(inverse,z))
            if len(basis)==curr:
                break
        assert len(basis)==curr
        B = np.zeros((curr,curr),dtype=np.int64)
        B[:prev,:prev]=A
        B[prev:,:prev]=np.stack(taps)
        A=B
    assert len(A)==len(N) and not np.any(np.triu(A))
    # Recheck actual tree values for explicit and each prescribed diagonal.
    # Full-rank normal columns certify every possible output assignment.
    check_count = 0
    for g in range(q):
        B=A.copy()
        np.fill_diagonal(B,g)
        V=weights(F,B,T)
        assert np.array_equal(V,V[:,normal])
        F.inverse(V[:,N])
        check_count += V.size
    return len(N),sum(sizes[i]<=p for i in range(len(T))),check_count


if __name__=="__main__":
    for q,p,extra in [(2,8,3),(3,8,2),(4,8,1),(5,8,1),(8,9,0)]:
        n,unreduced,checks=universal(Field(q),p,extra)
        print(f"F{q}, order {p}: {n}/{unreduced} normal trees; all {q} diagonals, {checks} exact stage/tree checks.")
