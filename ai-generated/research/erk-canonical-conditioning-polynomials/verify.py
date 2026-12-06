#!/usr/bin/env python3
"""Exact path/aggregate relative perturbation replay for lumping and cloning."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import defaultdict
from math import prod, comb

def perturb_poly(A,b):
    n=len(b);C=defaultdict(Q)
    for ell in range(1,n+1):
        for path in combinations(range(n),ell):
            w=b[path[-1]]*prod(A[i][j] for j,i in zip(path,path[1:]))
            if not w: continue
            S=(('b',path[-1]),)+tuple(('a',i,j) for j,i in zip(path,path[1:]))
            for k in range(ell+1):
                for V in combinations(S,k):C[ell,tuple(sorted(V))]+=w
    return {key:w for key,w in C.items() if w}

def profile(C):
    D=defaultdict(Q)
    for (ell,S),w in C.items():D[len(S),ell]+=abs(w)
    return dict(D)

def grouping(C,g):
    E=defaultdict(Q)
    def sub(e):return (e[0],)+tuple(g[i] for i in e[1:])
    for (ell,S),w in C.items():E[ell,tuple(sorted(map(sub,S)))]+=w
    return {key:w for key,w in E.items() if w}

def W(A,b):
    n=len(b);v=[Q(1)]*n;out=[]
    for ell in range(n):
        out.append(sum(abs(x)*y for x,y in zip(b,v)))
        v=[sum(abs(A[i][j])*v[j] for j in range(n)) for i in range(n)]
    while out and not out[-1]:out.pop()
    return out

def check_profile(A,b,C):
    D=profile(C);ww=W(A,b)
    for ell in range(1,len(b)+1):
        v=ww[ell-1] if ell<=len(ww) else 0
        assert D.get((ell,ell),0)==v
        for k in range(ell+1):assert D.get((k,ell),0)<=comb(ell,k)*v
    return D

def clone(A,b,m):
    g=[i for i in range(len(b)) for _ in range(m)];n=len(g)
    return [[A[g[i]][g[j]]/m for j in range(n)] for i in range(n)],[b[i]/m for i in g],g

def relation(A,b,B,c,g):
    for i in range(len(b)):
        for J in range(len(c)):
            assert sum(A[i][j] for j in range(len(b)) if g[j]==J)==B[g[i]][J]
    assert [sum(b[i] for i in range(len(b)) if g[i]==J) for J in range(len(c))]==c

A=[[Q(0),Q(0),Q(0)],[Q(1,2),Q(0),Q(0)],[Q(-1),Q(2),Q(0)]]
b=[Q(1,3),Q(-1,4),Q(11,12)]
C=perturb_poly(A,b);D=check_profile(A,b,C)
for m in (2,3):
    E,v,g=clone(A,b,m);relation(E,v,A,b,g)
    G=perturb_poly(E,v);assert grouping(G,g)==C and check_profile(E,v,G)==D
    for (ell,S),w in G.items():
        if len(S)==1:
            u=S[0];U=(u[0],)+tuple(g[j] for j in u[1:])
            assert w==C[ell,(U,)]/m**(1 if u[0]=='b' else 2)
    print(f'{m}-fold cloning: exact aggregate profiles unchanged; edge/weight first variations scaled by m^-2/m^-1.')
# Add cancellation inside classes and opposite signed split coefficients.
E,v,g=clone(A,b,3)
for k in range(3):
    i=3*k+2
    E[i][3*k]+=Q(2);E[i][3*k+1]-=Q(2)
    v[3*k]+=Q(3);v[3*k+1]-=Q(3)
E[3][0]+=Q(4);E[3][1]-=Q(4)
relation(E,v,A,b,g)
G=perturb_poly(E,v);P=check_profile(E,v,G)
assert grouping(G,g)==C and all(P.get(k,0)>=w for k,w in D.items())
assert any(P.get(k,0)>D.get(k,0) for k in P)
print('Signed cancellation within and between classes: exact grouped perturbation polynomials coincide, profiles strictly increase.')
# Append dead stages with incoming but no outgoing edges to a live stage.
n=len(v);E2=[row+[Q(0)]*2 for row in E]
E2.append([Q(1)]*n+[Q(0),Q(0)])
E2.append([Q(-2)]*n+[Q(3),Q(0)])
v2=v+[Q(0),Q(0)]
assert perturb_poly(E2,v2)==G and W(E2,v2)==W(E,v)
print('Two dead stages pruned: every polynomial coefficient and absolute path coefficient unchanged.')

# Exact slope perturbation test for nonlinear 1-Lipschitz |y| and scalar linear L y.
def solve(A,b,y,h,f,e):
    k=[]
    for i in range(len(b)):
        k.append(f(y+h*sum(A[i][j]*k[j] for j in range(i)))+e[i])
    return y+h*sum(w*z for w,z in zip(b,k))
step=Q(3,10);eps=Q(1,17);y=Q(2,7)
bound=step*eps*sum(w*step**k for k,w in enumerate(W(A,b)))
ref=solve(A,b,y,step,abs,[Q(0)]*3)
for signs in product((-1,1),repeat=3):
    err=solve(A,b,y,step,abs,[s*eps for s in signs])-ref
    assert abs(err)<=bound
B=[[abs(a) for a in row] for row in A];c=list(map(abs,b))
ref=solve(B,c,Q(0),step,lambda x:x,[Q(0)]*3)
err=solve(B,c,Q(0),step,lambda x:x,[eps]*3)-ref
assert err==step*eps*sum(w*step**k for k,w in enumerate(W(B,c)))
print('All 8 signed nonlinear slope cases satisfy the bound; nonnegative linear example attains it exactly.')
