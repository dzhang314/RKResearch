#!/usr/bin/env python3
"""Three missing roots replace the forward inner stop."""
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path
from runpy import run_path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

old=run_path(str(Path(__file__).resolve().parent.parent /
                 'erk16-width25-seven-seeds-seven-contrast-nine-pools-103' /
                 'replay.py'))
P,X,u,v,x,z,zero=(old[t] for t in ('P','X','u','v','x','z','zero'))
inv,jacobi,ev,exact,cof,gcd,specialize,kernel,tools=(
    old[t] for t in ('inv','jacobi','ev','exact','cof','gcd','specialize','kernel','tools'))


def forms(adjacent):
    A,B=jacobi(6),jacobi(7)
    Au,Az,Bu,Bz=ev(A,u),ev(A,z),ev(B,u),ev(B,z)
    if adjacent:
        T=exact(Au*ev(B,x)-Bu*ev(A,x),x-u)
        guard=T.compose(u,v,z)
        W=exact(T-guard,x-z)
    else:
        mu=exact(u*Bu*Az-z*Au*Bz,z-u)
        guard=exact(Au*Bz-Az*Bu,z-u)
        W=exact(Bu*Bz*ev(A,x)+(mu+guard*x)*ev(B,x),(x-u)*(x-z))
    outer=[[u**k*inv(k+n+1) for k in range(5)] for n in (1,2)]+[
        [sum(((-1)**j*comb(k,j)*v**j*inv(j+n+1) for j in range(k+1)),zero)
         for k in range(5)] for n in (1,2)]
    raw=cof(outer)
    assert gcd(raw)==u*v
    c=[exact(q,u*v) for q in raw]
    q=sum((f*x**k for k,f in enumerate(c)),zero)
    tail=lambda n:(1-x**n)*inv(n)
    right=exact(sum((f*(z*tail(k+1)-(1+z)*tail(k+2)+tail(k+3))
                     for k,f in enumerate(c)),zero),(x-1)**2*(x-z)**2)
    norms=[zero]*3
    d=W.degrees()[2]
    assert d==(5 if adjacent else 6)
    for i in range(d+1):
        L=nmod_poly([1],P)
        for j in range(d+1):
            if i!=j:L=L*(X-j)*inv((i-j)%P)
        tmp=W.resultant(q+i,'x')
        for k in range(3):norms[k]+=int(L[k])*tmp
    E=norms+[W.resultant(right,'x')]
    assert [s.degrees()[:2] for s in E]==(
        [(54,40),(48,32),(42,24),(48,35)] if adjacent else
        [(60,60),(54,54),(48,48),(54,48)])
    return A,B,guard,W,c[4],E


def univariate(q):
    assert q.degrees()[1:]==(0,0)
    return nmod_poly([int(q[(j,0,0)]) for j in range(q.degrees()[0]+1)],P)


def independent_integral(nu,W,E):
    g=univariate(gcd([a.resultant(b,'v') for a,b in combinations(E,2)]))
    fs=g.factor()[1]
    assert g.degree()==788 and len(fs)==19
    M=fmpz_mod_poly_ctx(P)
    out=[]
    for f,_ in fs:
        F=fq_default_ctx(modulus=M([int(c) for c in f]),fq_type='FQ_NMOD',var='w')
        K=fq_default_poly_ctx(F); U=F.gen()
        guard=specialize(nu,U,K,F)
        if guard.is_zero():continue
        q=gcd([specialize(e,U,K,F) for e in E])
        assert not q.is_zero()
        while (r:=q.gcd(guard)).degree()>0:q//=r
        if q.degree():
            h=q.factor()[1]
            assert f.degree()==1 and len(h)==1 and h[0][0].degree()==1
            assert h[0][1]==(8 if U==1 else 4)
            out.append((int(U),int(-h[0][0][0]/h[0][0][1])))
    prior=[(19,36),(32,59),(36,19),(59,32),(64,68),(65,65),(68,64)]
    assert sorted(out)==[(1,1)]+prior
    old['split_independent'](W,prior)
    f=nmod_poly([sum(int(c) for (i,j,k),c in W.to_dict().items() if k==n)%P
                   for n in range(7)],P)
    assert f.degree()==6 and f.factor()[1]==[(f*inv(int(f[6])),1)]
    F=fq_default_ctx(P,6,'w'); K=fq_default_poly_ctx(F)
    rr=[t for t,m in K([int(c) for c in f]).roots()]
    assert len(rr)==6
    outer,val,_,_=tools(F)
    base=kernel(outer(F(1),F(0)),5,F)
    assert len(base)==2
    for a,b in combinations(rr,2):
        assert not kernel([[val(q,t) for q in base] for t in (a,b)],2,F)
    print('full pencil projection degree 788, eight pairs, 120 pair-rank tests')


def dependent_integral(B):
    F=fq_default_ctx(P,4,'w'); K=fq_default_poly_ctx(F)
    rr=[t for t,m in K([int(c) for c in B]).roots()]
    assert len(rr)==7 and len(set(rr))==7 and all(t!=0 and t!=1 for t in rr)
    outer,val,_,right=tools(F)
    counts=[0,0]
    for a,b in permutations(rr,2):
        room=kernel(outer(a,b),5,F)
        rem=[t for t in rr if t!=a and t!=b]
        for ms in combinations(rem,3):
            assert not kernel([[val(q,t) for q in room] for t in ms],len(room),F)
            counts[0]+=1
        for ms in combinations(rem,2):
            vals=[[val(q,t) for q in room] for t in ms]
            for a0 in rem:
                if a0 not in ms:
                    assert not kernel(vals+[[right(q,b,a0) for q in room]],len(room),F)
                    counts[1]+=1
    assert counts==[420,1260]
    print('dependent full pencil, missing-factor allocations',counts)


def adjacent_projection():
    A,B,rho,W,C4,E=forms(True)
    groups=[E,[C4,E[0],E[1],E[3]],[C4,E[0],E[1],E[2]]]
    gs=[univariate(gcd([rho.resultant(f,'v') for f in group])) for group in groups]
    assert [g*inv(int(g[g.degree()])) for g in gs]==[A**10]+[nmod_poly([1],P)]*2
    print('one nonouter escape projected gcds A6^10, 1, 1')


def double_escape_grid(A):
    F=fq_default_ctx(P,6,'w'); K=fq_default_poly_ctx(F)
    rr=[a for a,m in K([int(c) for c in A]).roots()]
    assert len(rr)==6 and len(set(rr))==6 and all(a!=0 and a!=1 for a in rr)
    outer,val,_,right=tools(F)
    count=0
    # Roles: first and last outer, previous reverse inner, three missing, two unmarked.
    for es in combinations(range(8),2):
        if es==(0,1):continue
        finite=tuple(i for i in range(6) if i not in es)
        n=min(4,4-2*sum(i<2 for i in es),4-sum(i in (3,4,5) for i in es),
              3 if 2 in es else 4)+1
        QI=[[F(i==j) for i in range(5)] for j in range(n)]
        for vals in permutations(rr,len(finite)):
            m=dict(zip(finite,vals)); rows=[]
            if 0 in m:rows+=outer(m[0],F(0))[:2]
            if 1 in m:rows+=outer(F(0),m[1])[2:]
            if 2 in m:
                if 1 in m:rows.append([right(q,m[1],m[2]) for q in QI])
                else:
                    rows.append([sum(((-1)**j*comb(k,j)*(1-m[2])**j*F(inv(j+2))
                                      for j in range(k+1)),F(0)) for k in range(n)])
            for j in (3,4,5):
                if j in m:rows.append([m[j]**k for k in range(n)])
            assert not kernel([r[:n] for r in rows],n,F)
            count+=1
    assert count==14400
    print('double escape with at most one outer: 14400 exact A6-grid ranks')


if __name__=='__main__':
    A,B,nu,W,C4,E=forms(False)
    assert A.gcd(B).is_one() and all(f.gcd(f.derivative()).is_one() for f in (A,B))
    independent_integral(nu,W,E)
    dependent_integral(B)
    adjacent_projection()
    double_escape_grid(A)
