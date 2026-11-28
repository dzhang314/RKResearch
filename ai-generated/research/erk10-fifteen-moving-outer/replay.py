#!/usr/bin/env python3
"""Exact (c,f) reduction, signed S-unit list and complete projective tests."""
from fractions import Fraction as Q
from functools import reduce, lru_cache
from math import gcd
from pathlib import Path
import sys
import sympy as S

y,c,f=S.symbols('y c f')
def I(p):
    return S.expand(sum(u/(i+1) for (i,),u in S.Poly(p,y).terms()))
def J(p):
    return S.expand(sum(u*y**(i+1)/(i+1) for (i,),u in S.Poly(p,y).terms()))
omega=210*c**3-336*c*c+168*c-28
D=1+c*omega
Q5=420*c**5-1050*c**4+1021*c**3-463*c**2+93*c-6
M=y**2*(y-c)**2
H=y*(y-c)*(c*(c-1)+(c*(omega-1)+2)*y)
A=S.Matrix([[I((1-y)*p*y**j) for j in range(4)] for p in (J(M),(y-f)*M,(y-f)*H)])
minors=[S.Poly((-1)**j*A[:,[i for i in range(4) if i!=j]].det(),c,f) for j in range(4)]
den=S.ilcm(*[S.denom(a) for m in minors for a in m.coeffs()])
assert den==160030080000 and S.factorint(den)=={2:10,3:6,5:4,7:3}
mn=[S.Poly(m.as_expr()*den,c,f,domain=S.ZZ) for m in minors]
assert all(max(max(i for i,j in q.monoms()),0)==8 and max(j for i,j in q.monoms())==2 for q in mn)
coef=[[[int(q.coeff_monomial(c**i*f**j)) for j in range(3)] for i in range(9)] for q in mn]

def homogeneous(q,p):
    d=q.degree()
    assert q.LC()%p and all(q.eval(i)%p for i in range(p))
    return d
def audit_rank():
    def coeff(q,k):return S.Poly(q.as_expr(),f).nth(k)
    a,b,d=(coeff(mn[0],k) for k in (2,1,0))
    res=[]
    for j in range(1,4):
        e,g,h=(coeff(mn[j],k) for k in (2,1,0))
        v=S.Poly((a*h-d*e)**2-(a*g-b*e)*(b*h-d*g),c,domain=S.QQ)
        assert v==S.Poly(S.resultant(mn[0].as_expr(),mn[j].as_expr(),f),c,domain=S.QQ)
        res.append(v)
    G=S.Poly(c**6*D**2*Q5,c,domain=S.QQ).monic()
    assert reduce(S.gcd,res)==G
    q=[r.exquo(G) for r in res]
    a,b,d=S.gcdex(q[0],q[1])
    u,v,w=S.gcdex(d,q[2])
    assert w.is_one and (u*a)*q[0]+(u*b)*q[1]+v*q[2]==w
    print('clearing denominator',den,'minor bidegrees',(8,2),'resultant degrees',[r.degree() for r in res])
    print('exact monic common resultant = monic(c^6 * D^2 * Q5); residual Bezout = 1')
    print('rank exclusions: D projectively rootless over F11, Q5 over F17',
          homogeneous(S.Poly(D,c),11),homogeneous(S.Poly(Q5,c),17))

def evalco(cp,cq,fp,fq,p):
    cm=[pow(cp,i,p)*pow(cq,8-i,p)%p for i in range(9)]
    fm=[fq*fq%p,fp*fq%p,fp*fp%p]
    return tuple(sum(a[i][j]*cm[i]*fm[j] for i in range(9) for j in range(3))%p for a in coef)
def proj(p):return [(i,1) for i in range(p)]+[(1,0)]
def split3(a,p):
    """Exact projective splitting; keep all-zero reduction (rank loss)."""
    u,v,w,z=a
    sq={j*j%p for j in range(p)}
    if not z:
        return not w or (v*v-4*u*w)%p in sq
    for r in range(p):
        s=(w+z*r)%p
        t=(v+s*r)%p
        if (u+r*t)%p==0 and (s*s-4*z*t)%p in sq:
            return True
    return False
def split_by_division(a,p):
    # Independent check, including arbitrary collisions and missing leading degree.
    a=list(a)
    if not any(a):return True
    while len(a)>1 and not a[-1]:a.pop()
    for r in range(p):
        while len(a)>1:
            q=[0]*(len(a)-1);q[-1]=a[-1]
            for i in range(len(q)-2,-1,-1):q[i]=(a[i+1]+r*q[i+1])%p
            if (a[0]+r*q[0])%p:break
            a=q
    return len(a)==1
def local_cuts(primes):
    allcuts=[]
    for p in primes:
        reject=[]
        for cp,cq in proj(p):
            tests=[evalco(cp,cq,fp,fq,p) for fp,fq in proj(p)]
            assert all(split3(a,p)==split_by_division(a,p) for a in tests)
            if not any(split3(a,p) for a in tests):
                reject.append(cp if cq else 'infinity')
                assert all(any(a) for a in tests)
        print('projective c exclusions mod',p,reject)
        allcuts.extend((p,z) for z in reject if isinstance(z,int))
    return allcuts

def unit_values():
    # This generation cutoff proves no completeness. The published exact
    # count of 63 primitive positive unordered triples, plus 63 independent
    # valid distinct triples here, is the completeness argument.
    B=5000
    H={1}
    for p in (2,3,5,7):
        nxt=set()
        for v in H:
            while v<=B:
                nxt.add(v); v*=p
        H=nxt
    triples=sorted((a,b,a+b) for a in H for b in H if a<=b and a+b in H and gcd(a,b)==1)
    assert len(triples)==63 and len(set(triples))==63
    vals={z for a,b,d in triples for z in (Q(a,d),Q(b,d),Q(d,a),Q(d,b),Q(-a,b),Q(-b,a))}
    def smooth(n):
        n=abs(n)
        for p in (2,3,5,7):
            while n and n%p==0:n//=p
        return n==1
    assert len(vals)==375 and all(smooth(n) for x in vals for n in (x.numerator,x.denominator,(1-x).numerator,(1-x).denominator))
    return sorted(vals),triples

def unit_sieve(U,strict=False):
    A=[(i,j) for i in range(len(U)) for j in range(len(U)) if i!=j]
    print('initial pairs',len(A),'all five anchors paid' if strict else 'only c and f anchors paid')
    counts=[]
    for p in (11,13,17,19,23,29,31,37,41):
        rp=[x.numerator*pow(x.denominator,-1,p)%p for x in U]
        @lru_cache(None)
        def feasible(a,b):
            v=evalco(a,1,b,1,p)
            if strict and any(v) and (not v[3] or not v[0] or not sum(v)%p):return False
            return split3(v,p)
        A=[(i,j) for i,j in A if feasible(rp[i],rp[j])]
        counts.append(len(A))
        print('  prime',p,'remaining',len(A))
        if len(A)<=5: print('  exact pairs',[(str(U[i]),str(U[j])) for i,j in A])
        if not A:break
    expected=[12098,1783,143,18,2,0] if strict else [32763,6835,1040,272,54,5,3,1,0]
    assert counts==expected

def integer_coeffs(expr):
    q=S.Poly(expr,c)
    return [int(q.nth(i)) for i in range(q.degree()+1)]
def emit(path,cuts):
    tmp=Path(__file__).with_name('portable-template.txt').read_text()
    def ll(u):
        if isinstance(u,str):return u
        if isinstance(u,int):return str(u)
        if isinstance(u,tuple):return '('+','.join(map(ll,u))+')'
        return '['+','.join(map(ll,u))+']'
    cases=[]
    for p,c0 in cuts:
        q=[[sum(row[i][j]*pow(c0,i,p) for i in range(9))%p for j in range(3)] for row in coef]
        n=f'cut_{p}_{c0}'
        cases.append(f'def {n}_coeff : List (List Int) := {ll(q)}')
        cases.append(f'theorem {n}_contract : contract {p} {c0} = {n}_coeff := by decide +kernel')
        cases.append(f'theorem {n}_split : rejects {p} {n}_coeff = true := by decide +kernel')
        cases.append(f'theorem {n} : excluded {p} {c0} = true := by\n  rw [excluded,{n}_contract,{n}_split]')
        cases.append(f'#print axioms RKCert.MovingOuterCore.{n}\n')
    data={'$COEF':coef,'$CUTS':cuts,'$D':integer_coeffs(D),'$Q':integer_coeffs(Q5),'$CASES':'\n'.join(cases)}
    for k,v in data.items():tmp=tmp.replace(k,ll(v))
    Path(path).write_text(tmp)

if __name__=='__main__':
    audit_rank()
    seed=A.subs({c:2,f:7})
    r29=lambda a:int(S.numer(a))*pow(int(S.denom(a)),-1,29)%29
    R=[[r29(seed[i,j]) for j in range(4)] for i in range(3)]
    U=[r29(m.as_expr().subs({c:2,f:7})) for m in minors]
    assert U[-1]==16
    assert U==[16*x%29 for x in [(-6)*22*15,6*22+6*15+22*15,-(6+22+15),1]]
    print('full-rank seed mod29',R,'kernel minor vector',U)
    cuts=local_cuts((11,13,17,19,23,29,31,37,41,43,47))
    assert cuts==[(13,7),(13,9),(13,11),(17,4),(23,5),(23,11),(29,3),(29,19),(31,20),(37,9),(41,13)]
    vals,triples=unit_values()
    print('verified',len(triples),'primitive positive pairs and',len(vals),'signed first coordinates; max c',max(x[2] for x in triples))
    unit_sieve(vals)
    unit_sieve(vals,True)
    if len(sys.argv)>1:emit(sys.argv[1],cuts)
