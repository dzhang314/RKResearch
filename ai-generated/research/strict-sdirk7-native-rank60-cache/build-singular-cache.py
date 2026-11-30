#!/usr/bin/env python3
"""Generate exact raw signed-reduction checkpoints for the rank-60 tapes.

This is NOT the proof checker. Lean checks each serialized list coefficient
(including raw length, so it may rewrite by equality of subtypes). The older
FLINT script interprets both residue fields and independently audits the inverse
candidates. No generated equality is accepted from this file alone.
"""
from argparse import ArgumentParser
from math import factorial
from pathlib import Path
import json


class Scalar:
    def __init__(self, p):
        self.p = p

    def num(self, x):
        return x % self.p

    def add(self, x, y):
        return (x+y) % self.p

    def neg(self, x):
        return (-x) % self.p

    def mul(self, x, y):
        return (x*y) % self.p

    def zero(self, x):
        return x == 0


class Quotient:
    # Exact list representation used by the executable, including asymmetry in
    # which factor drives the Horner folds. No polynomial canonicalization.
    def __init__(self, base, relation):
        self.base = base
        self.relation = tuple(relation)
        self.d = len(relation)-1

    def num(self, n):
        return (self.base.num(n),)

    def add(self, x, y):
        k = min(len(x), len(y))
        return tuple(self.base.add(a,b) for a,b in zip(x,y))+x[k:]+y[k:]

    def neg(self, x):
        return tuple(map(self.base.neg, x))

    def zero(self, x):
        return all(map(self.base.zero,x))

    def scale(self, c, x):
        return () if self.base.zero(c) else tuple(self.base.mul(c,e) for e in x)

    def shift(self, x):
        if not x:
            return ()
        t = x[self.d] if len(x)>self.d else self.base.num(0)
        return self.add((self.base.num(0),)+x[:self.d],self.scale(t,self.relation))

    def mul(self, x, y):
        v = ()
        for c in reversed(x):
            v = self.add(self.scale(c,y),self.shift(v))
        return v


def horner(r, x, a):
    s = r.num(0)
    for c in reversed(a):
        s = r.add(r.num(c),r.mul(x,s))
    return s


def power(r, x, n):
    s = r.num(1)
    for _ in range(n):
        s = r.mul(x,s)
    return s


def build(c, udata):
    letter = c['front']
    front = letter == 'A'
    p,L = (31,88) if front else (23,11)
    assert c['z30'][-1]==[L,0] and udata['prime']==p
    U = Quotient(Scalar(p), (1,2))
    uu = (0,1)
    rel = [U.neg(U.mul(horner(U, uu, col[:2]),power(U,U.num(L),29-i)))
           for i,col in enumerate(c['z30'][:30])]
    Z = Quotient(U, rel)
    num, add, mul, neg = Z.num, Z.add, Z.mul, Z.neg
    one, zero = num(1), num(0)
    def sub(x,y): return add(x,neg(y))
    def powr(x,n): return power(Z,x,n)
    def total(x):
        acc = zero
        for a in reversed(list(x)):
            acc = add(a,acc)
        return acc
    def prod(x):
        acc = one
        for a in reversed(list(x)):
            acc = mul(a,acc)
        return acc
    def gap(a):
        s = zero
        for x in reversed(a):
            s = add(horner(Z,u,x[:2]),mul(z,s))
        return s
    z = mul((U.num(0),U.num(1)),num(udata['leadInv']))
    u = (uu,)
    ca,cb = c['quarticReads'][1]
    a,b = gap(ca),gap(cb)
    vi = tuple(map(tuple,udata['gapInv']))
    v = mul(neg(a),vi)
    def bank(t):
        return [mul(mul(num(2),powr(t,2)),sub(t,one)),
          neg(mul(mul(mul(num(2),t),sub(t,num(2))),sub(mul(num(2),t),one))),
          mul(sub(t,num(2)),powr(sub(t,one),2))]
    def adv(t):
        return [neg(mul(num(6),t[0])),mul(num(6),sub(t[0],t[1])),
          sub(mul(num(3),t[1]),mul(num(6),t[2])),mul(num(2),t[2])]
    def beta(h,k,e):
        return total(total(mul(mul(mul(h0,k0),powr(z,i+j)),
             num(5040*factorial(i+e)*factorial(j)//factorial(i+j+e+1)))
             for j,k0 in enumerate(k)) for i,h0 in enumerate(h))
    h = bank(u) if front else [num(2),neg(num(4)),one]
    k = bank(v)
    T = beta(h,adv(k),0)
    X = [mul(T,add(one,u)),mul(T,add(one,mul(num(2),u)) if front else sub(num(3),u)),
         mul(z,beta(h,adv(k),1)),mul(z,beta(adv(h),k,1)),
         mul(T,sub(sub(z,one),mul(num(2),v))),
         mul(T,sub(sub(z,one),v)),mul(T,sub(z,one))]
    H = mul(z,T)
    K = sub(add(one,mul(num(2),v)),mul(v,v))
    P = mul(num(2),u)
    Q = add(u,num(2)) if front else sub(num(4),mul(num(2),u))
    def cut(i): return [j for j in range(7) if j!=i]
    def coeff_product(l,r):
        acc = []
        for y in reversed(l):
            acc = [add(a,b) for a,b in zip_l(len(r),[mul(y,x) for x in r],[zero]+acc)]
        return acc
    def zip_l(n,a,b):
        size=max(n,len(b))
        return zip(a+[() for _ in range(size-n)], b+[() for _ in range(size-len(b))])
    def nodal(i):
        coeff = [one]
        for j in reversed(cut(i)):
            coeff = coeff_product([neg(X[j]),one],coeff)
        return coeff
    C = [nodal(i) for i in range(7)]
    E = [powr(H,i) for i in range(7)]
    W = [total(mul(mul(e,de),num(420//(j+1)))
           for j,(e,de) in enumerate(zip(cpoly,E))) for cpoly in C]
    D = [prod(sub(X[i],X[j]) for j in cut(i)) for i in range(7)]
    R = [add(mul(sub(X[6],xi),mul(neg(K),W[5])),
             mul(sub(xi,X[5]),neg(W[6]))) for xi in X]
    # Left association is literal in the Lean *, not factored out.
    M = [add(mul(mul(mul(sub(X[1],xi),W[0]),P),R[1]),
             mul(mul(mul(sub(xi,X[0]),W[1]),Q),R[0])) for xi in X]
    DW = [mul(d,w) for d,w in zip(D,W)]
    Sq = [mul(mul(powr(R[i],2),powr(M[i],2)),prod(DW[j] for j in cut(i))) for i in range(7)]
    wt = tuple(map(tuple,udata['guardInv']))
    st = tuple(map(tuple,udata['squareInv']))
    def flat(s):
        return [tuple(q)+(0,)*(2-len(q)) for q in s]+[(0,0)]*(30-len(s))
    def check_unit(a):
        assert flat(a)==flat(one)
    check_unit(mul(num(L),num(udata['leadInv'])))
    check_unit(mul(b,vi))
    check_unit(mul(mul(mul(T,K),prod(W)),wt))
    check_unit(mul(total(Sq),st))
    return {'rel':rel,'a':a,'b':b,'v':v,'T':T,'X':X,'H':H,'K':K,'P':P,'Q':Q,
            'C':C,'E':E,'W':W,'D':D,'R':R,'M':M,'DW':DW,'Sq':Sq}


def lean(cache):
    header = """module
public import SDIRKSevenSingularCacheProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour
set_option maxRecDepth 8192
"""
    def lit(x):
        return json.dumps(x, separators=(',', ':'))
    def vec(x):
        return '(singularZVecVal '+lit(x)+')'
    def bank(x):
        assert len(x)==7
        return '(singularCacheBank [\n    '+',\n    '.join(map(vec,x))+'\n  ])'
    out = [header]
    for front, row in cache.items():
        for k,x in row.items():
            if k=='C':
                out.append(f'def singularCached{front}{k} : Fin 7 → List SingularZVec :=\n'
                  '  singularCacheBankList [\n    '+',\n    '.join('['+','.join(map(vec,c))+']' for c in x)+'\n  ]\n')
            elif k in ('X','E','W','D','R','M','DW','Sq'):
                out.append(f'def singularCached{front}{k} : Fin 7 → SingularZVec :=\n  '+bank(x)+'\n')
            else:
                out.append(f'def singularCached{front}{k} : SingularZVec := singularZVecVal '+lit(x)+'\n')
        out.append(f'def singularCache{front} : SingularUnitCache where\n'+
          ''.join(f'  {k} := singularCached{front}{k}\n' for k in row))
    out.append('end RKResearch.Certified.MixedResidue.AAFour\nend\n')
    return '\n'.join(out)


if __name__=='__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('projection',type=Path)
    ap.add_argument('inverse',type=Path)
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--json',type=Path)
    a = ap.parse_args()
    p,i = (json.loads(x.read_text()) for x in (a.projection,a.inverse))
    cache = {x['front']:build(x,y) for x,y in zip(p,i,strict=True) if x['front']==y['front']}
    assert sorted(cache)==['A','Z']
    if a.lean:
        a.lean.write_text(lean(cache))
    if a.json:
        a.json.write_text(json.dumps(cache,separators=(',',':'))+'\n')
    for f,row in cache.items():
        print(f, 'rank-60 normalized relation, gap, guard, square exact multiplication passed;',
              f"{sum(len(q) for q in row['X'])} retained X coefficients",
              f"{sum(len(q) for q in row['W'])} retained cardinal coefficients")
