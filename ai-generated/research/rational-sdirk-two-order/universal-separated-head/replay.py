#!/usr/bin/env python3
"""Exact proof sanity: actual separated-head SDIRK constructions over Z[1/p!]."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from sys import argv

def dot(a, b):
    return sum(x*y for x, y in zip(a, b) if x and y)

def mv(M, v):
    return [dot(row, v) for row in M]

def linear_rows(M, D):
    columns = list(zip(*D))
    return [mv(columns, row) for row in M]

def det(M):
    A = [list(map(F,row)) for row in M]
    n, ans = len(A), F(1)
    for i in range(n):
        j = next((j for j in range(i,n) if A[j][i]), None)
        if j is None:
            return F(0)
        if i != j:
            A[i],A[j] = A[j],A[i]
            ans = -ans
        q = A[i][i]
        ans *= q
        for j in range(i+1,n):
            if A[j][i]:
                k = A[j][i]/q
                A[j] = [x-k*y for x,y in zip(A[j],A[i])]
    return ans

def adj(M):
    return [[(-1)**(i+j)*det([row[:i]+row[i+1:]
                for k,row in enumerate(M) if k != j])
             for j in range(len(M))] for i in range(len(M))]

def inverse(M):
    a = det(M)
    assert a
    return [[x/a for x in row] for row in adj(M)]

def egcd(a,b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    d,x,y = egcd(b,a%b)
    return d,y,x-(a//b)*y

def primes(n):
    return [a for a in range(2,n+1) if all(a%b for b in range(2,int(a**.5)+1))]

def paid(n,p):
    for q in primes(p):
        while n % q == 0:
            n //= q
    return n == 1

def bad_primes(n,p):
    n = abs(n)
    for q in primes(p):
        while n % q == 0:
            n //= q
    ans, q = [], p+1
    while q*q <= n:
        if n%q == 0:
            ans.append(q)
            while n%q == 0:
                n //= q
        q += 1
    if n > 1:
        ans.append(n)
    return ans

def hilbert(r,d):
    return [[F(1,1+i+j) for j in range(d)] for i in range(r)]

def ev(x,n):
    return [x**j for j in range(n)]

def modf(x,q):
    x = F(x)
    return x.numerator * pow(x.denominator,-1,q) % q

def samples(H,d,p=None):
    """Choose a completion by scanning the d-point evaluation grid."""
    basis = {}
    def add(row):
        v = [modf(x,p) for x in row] if p else list(map(F,row))
        for k, b in sorted(basis.items()):
            u = v[k]
            v = [(a-u*w)%p if p else a-u*w for a,w in zip(v,b)]
        for k,u in enumerate(v):
            if u:
                basis[k] = [a*pow(u,-1,p)%p if p else a/u for a in v]
                return True
        return False
    for row in H:
        assert add(row)
    out = [x for x in range(d) if len(basis) < d and add(ev(x,d))]
    assert len(out) == d-len(H) and len(basis) == d
    return out

def pivot_columns(M,mod=None):
    A = [[modf(x,mod) for x in row] if mod else list(map(F,row)) for row in M]
    pivots = []
    for j in range(len(A[0])):
        i = len(pivots)
        k = next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None:
            continue
        A[i],A[k] = A[k],A[i]
        u = pow(A[i][j],-1,mod) if mod else 1/A[i][j]
        for k in range(i+1,len(A)):
            v = A[k][j]*u
            if v:
                A[k] = [(x-v*y)%mod if mod else x-v*y for x,y in zip(A[k],A[i])]
        pivots.append(j)
        if len(pivots) == len(A):
            break
    return pivots


def crt(v,q,w,m):
    return v + q*((w-v)*pow(q,-1,m)%m)

def times_x_minus(f,a):
    return [-a*f[0]] + [x-a*y for x,y in zip(f,f[1:])] + [f[-1]]

def poly_eval(f,x):
    z = 0
    for a in reversed(f):
        z = z*x+a
    return z

def cube_root_floor(p):
    j = 1
    while (j+1)**3 <= p:
        j += 1
    return j

class Method:
    def __init__(self,p):
        self.p = p
        self.eps = p%2
        self.A = [[F(1)]] if self.eps else [[F(1)],[F(-1),F(1)]]
        self.b = [F(1)] if self.eps else [F(1,2)]*2
        self.c = [1] if self.eps else [1,0]
        self.pure, self.reps = {}, {}
        self.probes = self.nonunit = self.copies = self.refreshes = 0
        self.main_roles = []
        self.last_head_weights = []
        self.coefficient_trace = None  # opt-in replay diagnostics

    def check_paid(self,D):
        assert all(paid(F(x).denominator,self.p) for row in D for x in row)

    def push(self, row, x, grade=None):
        assert len(row) == len(self.A)+1 and row[-1] == 1 and sum(row) == x
        self.check_paid([row])
        if grade:
            self.pure[len(self.A)] = grade
        self.A.append(row)
        self.c.append(x)
        return len(self.A)-1

    def moment_rows(self,r):
        return [[bi*x**j for bi,x in zip(self.b,self.c)] for j in range(r)]

    def base_decoder(self,d):
        M = hilbert(d,d)
        D = linear_rows(inverse(M),self.moment_rows(d))
        self.check_paid(D)
        return D

    def feed(self,x,D):
        return [dot(col,[F(x**(j+1),j+1)-x**j for j in range(len(D))])
                for col in zip(*D)]

    def bank_spec(self,P,d):
        r = P-d
        h = d-r-1
        H = hilbert(r+1,d)
        assert r >= 0 and h > 0
        u = samples(H,d)
        C = H+[ev(x,d) for x in u]
        d1 = det(C)
        assert d1
        bad = bad_primes(d1.numerator,self.p)
        v, mod = ([0]*h,1) if bad else (u[:],1)
        for e in bad:
            v = [crt(x,mod,y,e) for x,y in zip(v,samples(H,d,e))]
            mod *= e
        E = H+[ev(x,d) for x in v]
        d2 = det(E)
        g,s,t = egcd(d1.numerator,d2.numerator)
        assert paid(g,self.p)
        c1,c2 = F(s*d1.denominator,g),F(t*d2.denominator,g)
        assert c1*d1+c2*d2 == 1
        bank = ((tuple(range(h)),C,d1,c1),
                (tuple(range(h,2*h)),E,d2,c2))
        return (P,d,u+v,bank,bool(bad))

    def repair_spec(self,P,d):
        H = hilbert(P-d+1,d)
        h = d-len(H)
        assert h > 0
        clocks, rows = [], H[:]
        for k in range(h+1):
            cols = pivot_columns(rows)
            assert len(rows) == len(cols)
            minor = det([[row[j] for j in cols] for row in rows])
            bad = [p for p in bad_primes(minor.numerator,self.p)
                   if len(pivot_columns(rows,p)) < len(rows)]
            assert all(len(pivot_columns(rows,p)) == len(rows)-1 for p in bad)
            def grows(x, p=None):
                return len(pivot_columns(rows+[ev(x,d)],p)) > len(pivot_columns(rows,p))
            def admissible(x):
                return all(grows(x,p) for p in bad) and (k == h or grows(x))
            x = next((x for x in range(d) if admissible(x)),None)
            if x is None:
                x, mod = 0,1
                for p in bad:
                    y = next(y for y in range(d) if grows(y,p))
                    x = crt(x,mod,y,p)
                    mod *= p
                x = next(x+j*mod for j in range(d) if admissible(x+j*mod))
            assert admissible(x)
            clocks.append(x)
            if k < h:
                rows.append(ev(x,d))
        choices = [tuple(j for j in range(h+1) if i!=j) for i in range(h+1)]
        mats = [H+[ev(clocks[j],d) for j in ids] for ids in choices]
        deltas = [det(M) for M in mats]
        g, w = 0,[]
        for x in deltas:
            g,a,b = egcd(g,x.numerator)
            w = [a*y for y in w]+[b]
        assert paid(g,self.p)
        coefficients = [F(a*x.denominator,g) for a,x in zip(w,deltas)]
        assert dot(coefficients,deltas)==1
        return (P,d,clocks,list(zip(choices,mats,deltas,coefficients)),
                bool(bad_primes(deltas[-1].numerator,self.p)))

    def append_banks(self,spec,D):
        _,d,clocks,*_ = spec
        assert len(D) == d-1
        m = len(self.A)
        bsave = self.b[:]
        for x in clocks:
            f = self.feed(x,D)
            i = self.push(f+[0]*(len(self.A)-len(f))+[1],x,d)
            if self.coefficient_trace is not None:
                self.coefficient_trace[0][i] = (x,D)
            self.b.append(F(0))
        self.probes += len(clocks)
        self.nonunit += spec[-1]
        assert self.b == bsave+[0]*len(clocks)
        return spec, tuple(range(m,len(self.A)))

    def bank_decoder(self,banks):
        spec, indices = banks
        P,d,clocks,choices,_ = spec
        assert len(indices) == len(clocks)
        assert all(self.pure[i] >= d and self.b[i] == 0 and self.c[i] == x
                   for x,i in zip(clocks,indices))
        data = self.moment_rows(P-d+1)
        basis = [[int(i == j) for j in range(len(self.A))] for i in indices]
        D = [[F(0)]*len(self.A) for _ in range(d)]
        for sample_rows,M,delta,c in choices:
            if not c:
                continue
            R = adj(M)
            assert linear_rows(R,M) == [[int(i==j)*delta for j in range(d)] for i in range(d)]
            for a,b in zip(D,linear_rows(R,data+[basis[i] for i in sample_rows])):
                for i,x in enumerate(b):
                    a[i] += c*x
        self.check_paid(D)
        return D

    def buy(self,P,d,D,spec):
        return self.bank_decoder(self.append_banks(spec(P,d),D))

    def lift(self,t,D,deep,old_heads,head=None):
        q,a = len(D), t-len(D)-1
        eta = list(reversed([2-2*k for k in range(1,a+1)]))
        head = list(range(t+1)) if head is None else head
        assert len(head) == t+1 and len(set(head)) == t+1
        c = head+eta
        m,s = len(self.A),len(c)
        U = []
        assert sum(x == 0 for x in c) == 2
        assert len(old_heads) == len(head)
        for x,ref in zip(head,old_heads):
            if ref is not None:
                assert ref < m and self.c[ref] == x and self.pure[ref] >= q+1
                f = self.A[ref][:-1]
            else:
                f = self.feed(x,deep)
            U.append(f+[0]*(m-len(f)))
        rhs = [(F(1,j+1) if j<t else F(0))-sum(x**j for x in eta)
               for j in range(t+1)]
        w = mv(inverse([list(r) for r in zip(*(ev(x,t+1) for x in head))]),rhs)+[F(1)]*a
        assert [dot(w,[x**j for x in c]) for j in range(t+1)] == [F(1,j+1) for j in range(t)]+[0]
        self.last_head_weights = w[:t+1]
        P = [[1]]
        for x in reversed(eta):
            P.append(times_x_minus(P[-1],x))
        L = [[wi*poly_eval(f,x) for wi,x in zip(w,c)] for f in P]
        S = [[F(0)]*s for _ in c]
        inv = [None]+[inverse([row[-l:] for row in L[:l]]) for l in range(1,a+1)]
        for i in range(s):
            l = min(a,s-1-i)
            for j,x in enumerate(mv(inv[l],[-L[k+1][i]/(k+1) for k in range(l)]) if l else []):
                S[s-l+j][i] = x
        assert linear_rows(L[:-1],S) == [[-x/(j+1) for x in L[j+1]] for j in range(a)]
        B = [[x+int(i==j) for j,x in enumerate(row)] for i,row in enumerate(S)]
        BT = linear_rows(B,[ev(x,q) for x in c])
        Dpad = [row+[0]*(m-len(row)) for row in D]
        U.extend(linear_rows([[F(c[i]**(j+1),j+1)-BT[i][j] for j in range(q)]
                              for i in range(t+1,s)],Dpad))
        H = []
        for j in range(a):
            f, g = [F(0)]*j+[F(1)], [F(0)]*(j+2)
            for k in reversed(range(j+1)):
                u = f[k]
                for h, y in enumerate(P[k]):
                    f[h] -= u*y
                    g[h] += u*y
                for h, y in enumerate(P[k+1]):
                    g[h] -= u*y/(k+1)
            h = [-x for x in g]
            h[0] += F(1,j+1)
            h[-1] -= F(1,j+1)
            assert h[-2:] == [0,0] and not any(f)
            H.append(h)
        Lv = [[wi*x**j for wi,x in zip(w,c)] for j in range(a)]
        wanted = [[bi*poly_eval(H[j],x) for bi,x in zip(self.b,self.c)]
                  for j in range(a)]
        extra = [[x-y for x,y in zip(r,u)]
                 for r,u in zip(wanted,linear_rows(Lv,U))]
        correction = linear_rows(inverse([r[-a:] for r in Lv]),extra)
        for i in range(a):
            U[t+1+i] = [x+y for x,y in zip(U[t+1+i],correction[i])]
        assert linear_rows(Lv,U) == wanted
        assert all(sum(row)+sum(b) == x for row,b,x in zip(U,B,c))
        self.check_paid(U+B+[w])
        indices = []
        for i,x in enumerate(c):
            ref = old_heads[i] if i <= t else None
            if ref is not None:
                assert not any(B[i][:i]) and U[i][:ref] == self.A[ref][:-1] and not any(U[i][ref:])
                indices.append(ref)
                self.copies += 1
            else:
                row = U[i]+[0]*(len(self.A)-m)
                for j,y in enumerate(B[i][:i]):
                    row[indices[j]] += y
                indices.append(self.push(row+[1],x,len(deep)+1 if i<=t else q+1))
                if self.coefficient_trace is not None and i<=t:
                    self.coefficient_trace[0][indices[-1]] = (x,deep)
        if self.coefficient_trace is not None:
            self.coefficient_trace[1].append(dict(t=t,m=m,s=s,q=q,c=c,S=S,Dpad=Dpad,
                                                  correction=correction,indices=indices,w=w))
        self.b = [F(0)]*len(self.A)
        for i,wi in zip(indices,w):
            self.b[i] += wi
        assert [dot(self.b,[x**j for x in self.c]) for j in (0,t)] == [1,0]
        return indices[:t+1]

    def build(self, future=False, depth=None, repair=False, taper=False):
        N = self.p//2
        L = depth if depth is not None else (
            max(1,isqrt(self.p//8)) if future else cube_root_floor(self.p))
        if repair and depth is None:
            L = max(1,isqrt(self.p)//2)
        assert L >= 1 and (future or not repair) and (repair or not taper)
        plan = self.repair_spec if repair else self.bank_spec
        self.depth = 'expiry' if taper else L
        pending = None
        self.future_roles = []
        self.jump_roles = []
        n0 = 3 if taper else L+2
        for n in range(1 if self.eps else 2,N+1):
            t = 2*n+self.eps
            if taper:
                L = isqrt(n)
            d0 = n-1+self.eps
            if n < n0:
                D = self.base_decoder(d0)
                self.lift(t,D,D,[None]*(t+1))
                continue
            if future and n > n0:
                assert pending[0][0] == t-2
                D = self.bank_decoder(pending)
                assert len(D) == d0+L+1 or (taper and len(D) == d0+L)
                self.future_roles.append((n,len(pending[1])))
                pending = None
                if len(D) < d0+L+1:
                    start = len(self.A)
                    D = self.buy(t-2,d0+L+1,D,plan)
                    assert len(self.A)-start == 2*L+2+self.eps
                    self.jump_roles.append((n,len(self.A)-start))
                base = D[:d0+1]
            else:
                D = self.base_decoder(d0)
                start = len(self.A)
                for k in range(1,L+2):
                    D = self.buy(t-2,d0+k,D,plan)
                    if k == 1:
                        base = D
                expected = ((L+1)*(L+2+self.eps) if repair else 2*(L+1)*(L+1+self.eps))
                assert len(self.A)-start == expected
            if future and n < N:
                pending = self.append_banks(plan(t,len(D)+1),D)
                assert len(pending[1]) == (2*L+2+self.eps if repair else 4*L+2+2*self.eps)
            refs, births = [], []
            for x in range(t+1):
                if x in self.reps:
                    i,m = self.reps[x]
                    renew = n-m > isqrt(m) if taper else (x-n)%L == 0
                    if not renew:
                        assert n-m <= (isqrt(m) if taper else L)
                        refs.append(i)
                        continue
                    self.refreshes += 1
                refs.append(None)
                births.append(x)
            if n > n0 and not taper:
                assert len(births) <= 2+(t+L-2)//L
            index = self.lift(t,base,D,refs)
            for x in births:
                self.reps[x] = index[x],n
            self.main_roles.append((n,len(births),len(refs)-len(births)))
            if pending is not None:
                assert all(self.b[i] == 0 for i in pending[1])
        assert pending is None
        return self


    def build_block_reuse(self, cap=None, centered=False):
        """Keep one deep decoder and pure head representatives per block."""
        assert cap is None or cap >= 1
        N, m = self.p//2, 1 if self.eps else 2
        self.block_roles = []
        def labels(n):
            t = 2*n+self.eps
            return [2*j for j in range(-n,n+self.eps+1)] if centered else list(range(t+1))
        while m <= N:
            t, d0 = 2*m+self.eps, m-1+self.eps
            D = self.base_decoder(d0)
            if m < 5:
                self.lift(t,D,D,[None]*(t+1),labels(m))
                m += 1
                continue
            B = min(isqrt(4*m),N-m+1,N if cap is None else cap)
            assert B <= m-1 and d0+B <= t-2
            start = len(self.A)
            for k in range(1,B+1):
                old = len(self.A)
                D = self.buy(t-2,d0+k,D,self.repair_spec)
                assert len(self.A)-old == 2*k+self.eps
            assert len(self.A)-start == B*(B+1+self.eps)
            prefix = tuple(tuple(row) for row in self.A)
            fixed = tuple(tuple(row) for row in D)
            refs = {}
            for n in range(m,m+B):
                head = labels(n)
                t = 2*n+self.eps
                old = len(self.A)
                assert refs.keys() <= set(head) and (t-1)//2 <= len(D) <= t-2
                indices = self.lift(t,D,D,[refs.get(x) for x in head],head)
                new_refs = dict(zip(head,indices))
                assert all(new_refs[x] == i for x,i in refs.items())
                assert all(self.pure[i] >= len(D)+1 for i in indices)
                assert len(self.A)-old == t+1-len(refs)+t-len(D)-1
                assert prefix == tuple(tuple(row) for row in self.A[:len(prefix)])
                assert fixed == tuple(tuple(row) for row in D)
                refs = new_refs
            self.block_roles.append((m,B,len(D),len(self.A)-start))
            m += B
        return self

def trees(p):
    ss, ff, kids = [1],[1],[()]
    def combine(total,lo=0):
        if total == 0:
            yield ()
        else:
            for i in range(lo,len(ss)):
                k = ss[i]
                if k > total:
                    break
                for tail in combine(total-k,i):
                    yield (i,)+tail
    for n in range(2,p+1):
        rr = list(combine(n-1))
        ss += [n]*len(rr)
        ff += [n*prod(ff[i] for i in row) for row in rr]
        kids += rr
    return ss,ff,kids

def verify(M,mod=None):
    """Independent unnormalized rooted recurrence, using integer scaling."""
    p,A,b,c,pure = M.p,M.A,M.b,M.c,M.pure
    if mod is None:
        d = lcm(*(F(x).denominator for row in A for x in row))
        e = lcm(*(x.denominator for x in b))
        aa = [[int(F(x)*d) for x in row] for row in A]
        bb = [int(x*e) for x in b]
    else:
        d,e = 1,1
        aa = [[modf(x,mod) for x in row] for row in A]
        bb = [modf(x,mod) for x in b]
    cut = (lambda v: v%mod) if mod else (lambda v:v)
    weights = [(i,x) for i,x in enumerate(bb) if x]
    nz = [[(i,x) for i,x in enumerate(row) if x] for row in aa]
    W = []
    @lru_cache(None)
    def AW(i):
        w = W[i]
        return [cut(sum(x*w[j] for j,x in row)) for row in nz]
    sizes, facts, children = trees(p)
    tests = 0
    for n,g,kids in zip(sizes,facts,children):
        v = [cut(prod(col)) for col in zip(*(AW(i) for i in kids))] if kids else [1]*len(A)
        W.append(v)
        assert cut(g*sum(x*v[i] for i,x in weights)-e*d**(n-1)) == 0, (p,n,kids,mod)
        for i,grade in pure.items():
            if n <= grade:
                assert cut(g*v[i]-n*d**(n-1)*c[i]**(n-1)) == 0,(p,n,i,kids,mod)
                tests += 1
    defect = (p+1)*dot(b,[x**p for x in c])-1
    assert defect == (-1 if p>=3 else (1 if p==1 else F(1,2)))
    if mod:
        assert gcd(modf(defect,mod),mod) == 1
    return len(W),tests

def receipt(p,future=False,repair=False,taper=False):
    assert p >= 1
    M = Method(p).build(future=future,depth=2 if future and not taper else None,
                        repair=repair,taper=taper)
    rr = verify(M)
    print("p",p,"width",len(M.A),"ordinary/local",rr,"probes/nonunit-first",M.probes,M.nonunit,
          "copies/refreshes",M.copies,M.refreshes,"main",M.main_roles,flush=True)
    if future:
        print("future depth/literal consumed banks",M.depth,M.future_roles,flush=True)
    if taper:
        print("genuine extra depth buys at square jumps",M.jump_roles,flush=True)
    if p == 10:
        mod = 11**2
        print("base-change",p,mod,verify(M,mod),"zero head weights mod 11",
              sum(modf(w,11)==0 for w in M.last_head_weights),flush=True)

def block_receipt(p, cap=None, centered=False):
    assert p >= 1
    M = Method(p).build_block_reuse(cap,centered)
    print("p",p,"width",len(M.A),"ordinary/local",verify(M),
          "probes/nonunit-first",M.probes,M.nonunit,"folds",M.copies,
          "block (start,length,depth,new width)",M.block_roles,flush=True)
    if centered:
        print("centered output l1",p,sum(map(abs,M.b)),flush=True)
    mod = 121 if p == 10 else 289 if p in (11,14,15) else None
    if mod is not None:
        print("base-change",p,mod,verify(M,mod),flush=True)


if __name__ == "__main__" and "--block-reuse" in argv:
    caps = [int(x.split("=")[1]) for x in argv if x.startswith("--block-cap=")]
    assert len(caps) <= 1
    cap = caps[0] if caps else None
    centered = "--centered-head" in argv
    orders = [x for x in argv[1:] if x not in ("--block-reuse","--centered-head")
              and not x.startswith("--block-cap=")]
    for p in map(int,orders or [10,11,12,13]):
        block_receipt(p,cap,centered)
elif __name__ == "__main__":
    taper = "--expiry-depth" in argv
    repair = "--rank-repair" in argv or taper
    future = "--future-probes" in argv or repair
    args = [x for x in argv[1:] if x not in ("--future-probes","--rank-repair","--expiry-depth")]
    default = [6,7,8,9,10,11,12,13] if taper else (
              [8,9,10,11,12,13] if future else [1,2,8,9,10,11,12,13])
    for p in map(int,args or default):
        receipt(p,future,repair,taper)
