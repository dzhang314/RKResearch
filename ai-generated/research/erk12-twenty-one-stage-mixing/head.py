"""Actual rational forward deformation and exact old-head tangent rank."""
from argparse import ArgumentParser
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import sympy as S
from literal import PLACES, TRACE_SHA, load, split
from orbit import det

BASE = ("", "1/3", "0 2/3", "1/12 1/3 -1/12", "7/4 -9 9/4 6",
        "-3/64 9/8 -9/64 -27/64 -1/64", "-65/4 81 9/4 -33 -1 -32")
WEIGHTS = "11/120 0 27/40 27/40 1/12 -8/15 1/120"
X, alpha = S.symbols("X alpha", nonzero=True)
Q = S.Rational

@cache
def size(t):
    return 1+sum(map(size,t))

@cache
def fact(t):
    return size(t)*prod(map(fact,t))

def multisets(pool, total, start=0):
    if total == 0:
        yield ()
        return
    for i in range(start,len(pool)):
        t = pool[i]
        n = size(t)
        if n > total:
            break
        for v in multisets(pool,total-n,i):
            yield (t,)+v

level = [None,((),)]
for n in range(2,8):
    level.append(tuple(multisets([t for ts in level[1:] for t in ts],n-1)))
assert list(map(len,level[1:])) == [1,1,2,4,9,20,48]

def old_head():
    return [list(map(Q,r.split())) for r in BASE], list(map(Q,WEIGHTS.split()))

def decoder(A, b):
    c = list(map(sum,A))
    e = lambda i,n: [Q(j==i) for j in range(n)]
    M = lambda n: [e(0,n),[1]*n,[Q(1,j+1) for j in range(n)],[Q(1,j+2) for j in range(n)]]
    rhs = [e(0,8),e(7,8),b+[0],[u*x for u,x in zip(b,c,strict=True)]+[0]]
    D3 = S.Matrix(M(4)).inv()*S.Matrix(rhs)
    f9 = [sum(D3[j,i]*Q(1,2)**(j+1)/(j+1) for j in range(4)) for i in range(8)]
    D4 = S.Matrix(M(5)+[[Q(1,2)**j for j in range(5)]]).inv()*S.Matrix(
        [r+[0] for r in rhs]+[e(8,9)])
    for i in range(9):
        u = sum((D4[j,i]-(D3[j,i] if j<4 and i<8 else 0))*Q(1,2)**(j+1)/(j+1)
                for j in range(5))
        assert not S.cancel(u)
    return A+[b,f9],D4

def evaluation(A):
    m = len(A)
    @cache
    def phi(t):
        return (tuple(S.cancel(prod(u)) for u in zip(*(advance(ch) for ch in t),strict=True))
                if t else (S.Integer(1),)*m)
    @cache
    def advance(t):
        return tuple(S.cancel(sum(a*t0 for a,t0 in zip(r,phi(t)))) for r in A)
    return phi,advance

def selected(M, at):
    M0 = M.subs(alpha,at)
    rows = M0.T.rref()[1]
    cols = M0.rref()[1]
    return S.factor(M[list(rows),list(cols)].det(method="domain-ge"))

def exact_old_family(trace):
    A,b = old_head()
    AA,D = decoder(A,b)
    def raw(e):
        a,b = e
        assert not b and len(a)<=1
        return Q(a[0]) if a else Q(0)
    assert [[raw(t) for t in r] for r in trace["rawA"][:9]] == AA
    assert S.Matrix([[raw(t) for t in r] for r in trace["forward_decoder"]]) == D
    assert AA[8][7] == Q(1,32)
    A[1][0] = alpha
    for row in A[2:]:
        z = row[1]
        row[1] = z/(3*alpha)
        row[0] += z-row[1]
    AA0,D0 = decoder(A,b)
    assert AA0[7:] == AA[7:] and D0 == D
    phi,advance = evaluation(AA0)
    c = advance(())
    assert c == (0,alpha,Q(2,3),Q(1,3),1,Q(1,2),1,1,Q(1,2))
    assert advance(((),))[1] == 0
    for i in (0,2,3,4,5,6,7,8):
        assert S.cancel(advance(((),))[i]-c[i]**2/2) == 0
    for ts in level[1:7]:
        for t in ts:
            assert S.cancel(sum(u*v for u,v in zip(b,phi(t)))-1/Q(fact(t))) == 0
    def rho(t):
        return S.Poly(S.expand(Q(size(t),fact(t))*X**(size(t)-1)-
                     sum(u*X**j for j,u in enumerate(D*S.Matrix(phi(t))))),X)
    for ts in level[1:6]:
        for t in ts:
            assert not rho(t)
    late = S.Matrix([phi(t) for ts in level[1:6] for t in ts])
    assert selected(late,Q(1,3)) == alpha**2*(9*alpha-4)**2/45349632
    assert selected(late,Q(4,9)).subs(alpha,Q(4,9))
    K = S.Poly(X*(X-1)*(2*X-1),X)
    C = []
    expected = [-(9*alpha-4)/108,-(9*alpha-4)**2/11664]
    for n,e in zip((6,7),expected,strict=True):
        for t in level[n]:
            if any(size(u)>=6 for u in t):
                continue
            f = rho(t).exquo(K)
            C.append([f.nth(j) for j in range(4)])
        M = S.Matrix(C)
        assert S.cancel(selected(M,Q(1,3))-e) == 0
        assert M.subs(alpha,Q(4,9)).rank() == (2 if n==6 else 4)
    for t in level[6]:
        h = rho(t)
        u = rho((t,))
        assert not u.eval(0) and not u.eval(1)
        assert S.cancel(u.eval(Q(1,2))-sum(h.nth(j)*Q(1,2)**(j+1)/(j+1) for j in range(6))) == 0
    print("Actual old 37 order-six gates identically; alpha!=0: true V5 rank 9, source ranks 2 and 4.")
    print("At alpha=4/9 alternate exact minors verify the same ranks; no true rank drop.")
    return A,b

def tangent():
    A,b = old_head()
    n = len(A)
    ids = [(i,j) for i in range(n) for j in range(i)]
    m = len(ids)
    @cache
    def phi(t):
        v = [Q(1)]*n
        J = [[Q(0)]*m for _ in range(n)]
        for u in t:
            y,D = advance(u)
            K = [[v0*d+y0*j for d,j in zip(row,old,strict=True)]
                 for v0,y0,row,old in zip(v,y,D,J,strict=True)]
            v = [u*w for u,w in zip(v,y,strict=True)]
            J = K
        return v,J
    @cache
    def advance(t):
        v,J = phi(t)
        y = [sum(a*u for a,u in zip(r,v)) for r in A]
        D = [[sum(a*w[k] for a,w in zip(r,J)) for k in range(m)] for r in A]
        for k,(i,j) in enumerate(ids):
            D[i][k] += v[j]
        return y,D
    rows = []
    for ts in level[1:7]:
        for t in ts:
            v,J = phi(t)
            rows.append([sum(w*r[k] for w,r in zip(b,J,strict=True)) for k in range(m)]+v)
    J = S.Matrix(rows)
    assert J.shape == (37,28) and J.rank() == 24
    ker = J.nullspace()
    assert len(ker) == 4 and all(J*v == S.zeros(37,1) for v in ker)
    assert S.Matrix.hstack(*ker).rank() == 4
    print("Exact rational old 37x28 derivative: rank24, 4 independent dual-number directions.")
    for i,v in enumerate(ker):
        print("F7 tangent",i,[(ids[j] if j<m else ("b",j-m),str(u)) for j,u in enumerate(v) if u])

def causal(det_data, trace):
    vals = []
    for p,v,s in PLACES:
        at = split(det_data,p,v,s)
        w = [at(a) for a in trace["reverse_b"]][12:18]
        L = [[at(a) for a in r] for r in trace["reverse"]]
        ys = [sum(r)%p for r in L[12:18]]
        xs = [(1-y)%p for y in ys]
        inv2 = pow(2,-1,p)
        r = ys[0]
        B = [
            [(y*(y-1)*pow(2*y-1,j,p))%p for y in ys] for j in range(4)
        ]+[
            [(y*y*(y-1)**2)%p for y in ys],
            [(y*(y-1)*(y-inv2)*(y-r))%p for y in ys]
        ]
        H = [
            [x*(x-1)*pow(2*x-1,j,p)%p for x in xs] for j in (1,3,2,4)
        ]
        pairs = [(i,j) for i in range(6) for j in range(i)]
        gates = list(product((0,1),range(4)))+list(product((2,3),(4,5)))
        M = [[w[i]*H[h][i]*B[k][j]%p for i,j in pairs] for h,k in gates]
        M += [[int(i==j) for i in range(15)] for j in (0,6,14)]
        a = det(M,p)
        assert a
        vals.append(a)
    print("Causal affine 15x15 tap gate determinants at four signed places:",vals)

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("literal",type=Path)
    p.add_argument("trace",type=Path)
    args = p.parse_args()
    trace = load(args.trace,TRACE_SHA)
    exact_old_family(trace)
    tangent()
    causal(load(args.literal),trace)

if __name__ == "__main__":
    main()
