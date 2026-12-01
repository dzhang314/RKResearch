"""All 7,813 ambient actual rooted derivatives; a paired characteristic-zero minor."""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import numpy as np
from literal import N, PLACES, certify_base, load, split
from orbit import graft

D = N*(N+1)//2
M = D-N
INDICES = [(i,j) for i in range(N) for j in range(i)]
CENSUS = [1,1,2,4,9,20,48,115,286,719,1842,4766]
LADDER = [1,2,4,8,15,26,42,66,97,134,174,214]

@cache
def size(t):
    return 1+sum(map(size,t))

@cache
def fact(t):
    return size(t)*prod(map(fact,t))

def levels():
    all_levels = []
    T = {()}
    for i,n in enumerate(CENSUS):
        assert len(T) == n
        all_levels.append(sorted(T))
        if i<11:
            T = set().union(*(graft(t) for t in T))
    return all_levels

def data_at(data, p, v, s):
    at = split(data,p,v,s)
    A = np.zeros((N,N),np.int64)
    assert [len(r) for r in data["A"]] == list(range(N))
    for i,row in enumerate(data["A"]):
        A[i,:i] = list(map(at,row))
    b,c = [np.array(list(map(at,data[key])),np.int64) for key in ("b","c")]
    assert np.all(A.sum(axis=1)%p == c)
    return A,b

def rows(A,b,p,lev):
    U = {}
    dx,dy = np.array(INDICES,dtype=int).T
    cols = np.arange(M)
    for order,ts in enumerate(lev,1):
        result = np.empty((len(ts),D),np.int64)
        for j,t in enumerate(ts):
            z = np.ones(N,np.int64)
            G = np.zeros((N,M),np.int64)
            for ch in t:
                u,H = U[ch]
                G = (u[:,None]*G+z[:,None]*H)%p
                z = z*u%p
            result[j,:M] = (b@G)%p
            result[j,M:] = z
            assert int(b@z)*fact(t)%p == 1
            if order<12:
                E = (A@G)%p
                E[dx,cols] = (E[dx,cols]+z[dy])%p
                U[t] = ((A@z)%p,E)
        yield result

def pivot_rows(rows,p):
    pivot = {}
    indices = []
    ladder = []
    for i,batch in enumerate(rows):
        for j,r in enumerate(batch):
            x = r.copy()
            for k in sorted(pivot):
                if x[k]:
                    x = (x-x[k]*pivot[k])%p
            u = np.flatnonzero(x)
            if len(u):
                k = u[0]
                pivot[k] = x*pow(int(x[k]),-1,p)%p
                indices.append((i,j))
        ladder.append(len(pivot))
    return indices,ladder

def eliminate(rows,p):
    A = np.array(rows,dtype=np.int64)
    m,n = A.shape
    i,d = 0,1
    cols = []
    for j in range(n):
        nz = np.flatnonzero(A[i:,j])
        if not len(nz):
            continue
        k = i+nz[0]
        if k!=i:
            A[[i,k]] = A[[k,i]]
            d = -d
        u = int(A[i,j])
        d = d*u%p
        A[i,j:] = A[i,j:]*pow(u,-1,p)%p
        A[i+1:,j:] = (A[i+1:,j:]-A[i+1:,j,None]*A[i,None,j:])%p
        cols.append(j)
        i += 1
        if i==m:
            break
    return i, (d if i==m==n else 0),cols

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("literal",type=Path)
    arg = ap.parse_args()
    data = load(arg.literal)
    certify_base(data)
    lev = levels()
    rows_selected = {}
    cols_selected = {}
    for p,v,s in PLACES:
        A,b = data_at(data,p,v,s)
        R = list(rows(A,b,p,lev))
        sel,rank = pivot_rows(R,p)
        assert rank == LADDER and len(sel) == 214
        if p not in rows_selected:
            rows_selected[p] = sel
            r,_,cc = eliminate([R[i][j,:] for i,j in sel],p)
            assert r==214
            cols_selected[p] = cc
        ss,cc = rows_selected[p],cols_selected[p]
        ri,det,_ = eliminate([R[i][j,cc] for i,j in ss],p)
        assert ri==214 and det
        h = sha256(json.dumps((ss,cc),separators=(",",":")).encode()).hexdigest()
        print(f"{p},{v},{s}: Jacobian ladder {rank}; joint minor det {det}; rows/columns {h}",flush=True)
    print("All 7,813 original rooted constraints transformed to ambient derivatives; real rank at least 214.")

if __name__=="__main__":
    main()
