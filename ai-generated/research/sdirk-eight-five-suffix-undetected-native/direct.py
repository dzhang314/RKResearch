#!/usr/bin/env python3
"""Literal quadrature and rank checks; finite fixtures are supplementary, not the proof."""
from ast import literal_eval
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import re


def solve(rows, n, p, free):
    a = [[x % p for x in row] for row in rows]
    piv = []
    for col in range(n):
        i = len(piv)
        match = next((j for j in range(i, len(a)) if a[j][col]), None)
        if match is None:
            continue
        a[i], a[match] = a[match], a[i]
        inv = pow(a[i][col], -1, p)
        a[i] = [u * inv % p for u in a[i]]
        for k in range(len(a)):
            if k != i:
                u = a[k][col]
                a[k] = [(w-u*v) % p for w, v in zip(a[k], a[i])]
        piv.append(col)
    assert all(not any(row) for row in a[len(piv):])
    x = list(free)
    for i, col in enumerate(piv):
        x[col] = (a[i][-1]-sum(a[i][k]*x[k] for k in range(n) if k not in piv)) % p
    assert all((sum(t*v for t,v in zip(row[:n],x))-row[-1]) % p == 0 for row in rows)
    return x


def integ(f,p):
    return sum(x*pow(i+1,-1,p) for i,x in enumerate(f))%p


def contract(y,m,d,p):
    # Build each cardinal numerator from its four linear factors, not from a certified residue.
    moments = [sum(n*pow(x,k,p) for n,x in zip(m,y))%p for k in range(5)]
    e, v = [], []
    for i in range(5):
        a=[1]
        for j,z in enumerate(y):
            if j == i:
                continue
            a=[((a[k-1] if k else 0)-z*(a[k] if k<len(a) else 0))%p for k in range(len(a)+1)]
        e.append(sum(t*pow(y[i],k,p) for k,t in enumerate(a))%p)
        v.append(sum(t*w for t,w in zip(a,moments))%p)
        assert v[-1] == m[i]*e[-1]%p
    assert all(sum(n*z*pow(x,k,p) for x,n,z in zip(y,m,d))%p == 0 for k in range(3))
    W=[u*v0%p for u,v0 in zip(e,v)]
    line=[((y[1]-x)*v[0]*d[0]+(x-y[0])*v[1]*d[1])%p for x in y]
    sq=sum(n*z*z for n,z in zip(m,d))%p
    card=sum(a*a*prod(W[:i]+W[i+1:]) for i,a in enumerate(line))%p
    assert card == (y[1]-y[0])**2*prod(W)*sq%p
    return sq,card


def finite_fields():
    f=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8FortyTwoClockData.lean').read_text()
    scale=int(re.search(r'def carrierScale : ℤ := (\d+)',f).group(1))
    nodes=[literal_eval(line.split('=>',1)[1].strip()) for line in
           f.split('def clockNum',1)[1].split('def pivot1',1)[0].splitlines() if ' => [' in line]
    assert len(nodes)==5
    for p,g,square in [(101,17,57),(103,3,35)]:
        x=[sum(c*pow(g,j,p) for j,c in enumerate(a))*pow(scale,-1,p)%p for a in nodes]
        # Read 8! integral (1-X)^k * (J-gI)^3(1) directly in ordinary ascending monomials.
        a=[1]
        for _ in range(3):
            a=[((a[i-1]*pow(i,-1,p) if i else 0)-g*(a[i] if i<len(a) else 0))%p for i in range(len(a)+1)]
        m=[]
        for _ in range(5):
            m.append(40320*integ(a,p)%p)
            a=[((a[i] if i<len(a) else 0)-(a[i-1] if i else 0))%p for i in range(len(a)+1)]
        w=solve([[pow(c,k,p) for c in x]+[m[k]] for k in range(5)],5,p,[0]*5)
        d=[g*g%p,(2*(g*x[1]+(x[1]-g)*g)-x[1]*x[1])%p]
        rows=[[w[i]*pow(x[i],k,p) for i in range(2,5)]+[-sum(w[i]*d[i]*pow(x[i],k,p) for i in range(2))] for k in range(3)]
        d+=solve(rows,3,p,[0]*3)
        sq,c=contract(x,w,d,p)
        assert sq==square and c!=0
        print(p,g,'literal reflected nodes',x,'ordinary masses',w,'normalized defect',d,'square/cardinal',sq,c)


def degeneracies():
    p=101
    h=sha256()
    n=z=c=r=0
    for sites in ([0,1,2,4,7],[2,2,3,4,7],[8,2,3,2,8],[0,0,0,0,0]):
        for mask in range(32):
            live=[j for j in range(5) if mask >> j & 1]
            for t in range(4):
                m=[((2*j+3)*(2*t+1)%p if j in live else 0) for j in range(5)]
                rows=[[m[j]*pow(sites[j],k,p) for j in live]+[0] for k in range(3)]
                fit=solve(rows,len(live),p,[7*(j+t+1)%p for j in live])
                d=[fit[live.index(j)] if j in live else (3*j+t)%p for j in range(5)]
                sq,card=contract(sites,m,d,p)
                n+=1;z+=len(live)<5;c+=len(set(sites))<5;r+=bool(sq)
                h.update(f'{sq},{card};'.encode())
    print('singular-safe five-site controls:',n,'with silent mass',z,'with coincident clock',c,
          'with nonzero square',r,h.hexdigest())


if __name__=='__main__':
    finite_fields()
    degeneracies()
