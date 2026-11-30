#!/usr/bin/env python3
"""Complete exact fixed corner bank tables and one common paid row triple."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import product,combinations
import json,sys
import sympy as S

PAIR=list(combinations(range(3),2))
KEYS=((0,1),(1,0),(1,1))

def exact(research):
    sys.path.insert(0,str(research/'strict-sdirk7-eight-real-visible-ghost'))
    from causal import causal,u,v,z
    Q,_=causal('A','A')
    X,σ=S.symbols('X sigma')
    L=[20*X**3-30*z*X**2+12*z*z*X-z**3,70*X**4-140*z*X**3+90*z*z*X**2-20*z**3*X+z**4]
    def bank(r,g):
        t=[1+i*g for i in range(3)]
        x=[z-a for a in t] if r else t
        qs=t if g==1 else [1,1,1]
        d=[S.interpolate([(a,b.subs(X,a)/q) for a,q in zip(x,qs)],X) for b in L]
        d.append(S.interpolate(list(zip(x,qs)),X))
        return [[S.expand(S.Poly(b,X).nth(i)) for i in range(3)] for b in d]
    banks=[bank(r,g) for r,g in product((False,True),(1,2))]
    dat=[]
    for a,b in product((1,2),repeat=2):
        f,g=banks[a-1],banks[b+1]
        M=[[g[i][j]-σ*f[i][j] if i<2 else f[i][j]-σ*g[i][j] for j in range(3)] for i in range(3)]
        rows=[]
        for ij,kl in KEYS:
            i,j=PAIR[ij];k,l=PAIR[kl]
            p=S.Poly(S.expand(M[i][k]*M[j][l]-M[i][l]*M[j][k]),σ)
            rows.append([S.expand(p.nth(i)) for i in range(3)])
        Δ=S.Poly(S.Matrix(rows).det(),z,domain=S.QQ)
        m=S.Poly(Q.subs({u:a,v:b}),z,domain=S.QQ).monic()
        while not m.nth(0):
            m=m.exquo(S.Poly(z,z))
        assert m.degree()==2
        quo,rem=Δ.div(m)
        rl=rem.clear_denoms()[1].primitive()[1]
        assert rl.degree()==1 and rl.gcd(m).degree()==0
        scale=rem.nth(1)/rl.nth(1)
        assert scale!=0 and Δ==quo*m+scale*rl
        raw=S.Poly(S.expand(Q.subs({u:a,v:b})),z,domain=S.QQ)
        if a==b==1: assert 120*raw==S.Poly(z*z,z)*m
        elif a==b==2: assert 3*raw==8*m
        else:assert 6*raw==S.Poly(z,z)*m
        dat.append((a,b,Δ,m,quo,rem,scale,rl))
    return z,banks,dat

head=lambda imp,ns: ['module',f'public import {imp}','','@[expose] public section',f'namespace {ns}','']
border='RKResearch.Certified.Graded.SDIRKSeven.Border'
stock='RKResearch.Certified.StrictSDIRK7.ExceptionalCorners'
stocktail=['',f'end {stock}','end','']
def term(n):
    r=S.Rational(n)
    if r.q==1:return '(%s:K)'%r.p
    return '((%s:K)/%s)'%(r.p,r.q)
def expof(f,z):
    p=S.Poly(f,z,domain=S.QQ)
    return ' + '.join(term(c)+(f'*z^{i}' if i else '') for (i,),c in reversed(p.terms()) if c) or '0'
def asc(P):
    a=P.all_coeffs()[::-1]
    assert all(c.q==1 for c in a)
    return [int(c) for c in a]

def emit(research):
    z,banks,data=exact(research)
    L=head('SDIRKSevenAABorderCoefficients',border)
    L+=['noncomputable section','variable {K : Type*} [Field K]','']
    for name,B in zip(('cornerF1','cornerF2','cornerR1','cornerR2'),banks):
        L+=['def '+name+' (z : K) : Fin 3 → Fin 3 → K :=',
            '  !['+',\n    '.join('!['+', '.join(expof(c,z) for c in row)+']' for row in B)+']','']
    for a,b,Δ,q,o,r,c,l in data:
        name=f'{a}{b}'
        L += [f'def cornerQ{name} (z : K) : K := {expof(q.as_expr(),z)}',
              f'def cornerDetQuot{name} (z : K) : K := {expof(o.as_expr(),z)}',
              f'def cornerRem{name} (z : K) : K := {expof(l.as_expr(),z)}',
              f'def cornerRemScale{name} : K := {term(c)}','']
        print(name, 'Q=',q.as_expr(),'; primitive remainder=',l.as_expr(),'; degree det',Δ.degree())
    L+=['end',f'end {border}','end','']
    J=head('Init',stock)
    J+=['def integerBanks : List (List (List (List Int))) :=',
        '  '+json.dumps([[[asc(S.Poly(24*e,z,domain=S.QQ)) for e in row] for row in B] for B in banks]),'']
    J+=['def cornerReceiptRows : List (Nat × Nat × List Int × List Int × List Int) := [']
    for i,(a,b,Δ,q,o,r,scale,l) in enumerate(data):
        J+=['  ('+', '.join([str(a-1),str(b+1),json.dumps(asc(q)),json.dumps(asc(24**6*o)),
                json.dumps(asc(24**6*r))])+')'+(',' if i<3 else ']')]
    J+=stocktail
    return {'SDIRKSevenAACornerBankData.lean':'\n'.join(L),
            'SDIRKSevenAACornerStockData.lean':'\n'.join(J)}

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('research',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--verify',action='store_true')
    a=p.parse_args()
    for k,v in emit(a.research).items():
        f=a.out/k
        if a.verify: assert f.read_text()==v
        else:f.write_text(v)
