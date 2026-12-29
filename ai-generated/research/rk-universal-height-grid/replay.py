"""Exact single-stage-per-tree universal height grids."""
from pathlib import Path
from runpy import run_path
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction
from math import factorial, gcd, prod
with redirect_stdout(StringIO()):
    trees=run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-finite-algebra-lift/replay.py"))["trees"]

def height(t):
    return 0 if not t else 1+max(map(height,t))

def size(t):
    return 1+sum(map(size,t))

def normal(t,q):
    a=Counter(normal(u,q) for u in t)
    return tuple(sorted(u for u,m in a.items() for _ in range(1+(m-1)%(q-1))))

def run(p,mod,q=None):
    loc=factorial(max(p-1,0))
    def F(x): return Fraction(x) if mod==0 else int(x)%mod
    def unit(x):
        if not x: return False
        if mod: return gcd(x,mod)==1
        m=abs(x.numerator*x.denominator)
        while gcd(m,loc)>1: m//=gcd(m,loc)
        return m==1
    def inv(x):
        assert unit(x), (p,mod,q,x)
        return 1/x if mod==0 else pow(x,-1,mod)
    def powr(x,k): return F(x**k) if not mod else pow(x,k,mod)
    def matinv(M):
        n=len(M)
        w=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(M)]
        # Height/order is a linear extension of the monomial lower set.
        for j in range(n):
            z=inv(w[j][j])
            w[j]=[F(a*z) for a in w[j]]
            for i in range(n):
                if i==j: continue
                a=w[i][j]
                if a: w[i]=[F(v-a*u) for v,u in zip(w[i],w[j])]
        assert all(w[i][j]==(i==j) for i in range(n) for j in range(n))
        return [row[n:] for row in w]
    def vecmat(v,M):
        return [F(sum(a*b for a,b in zip(v,col))) for col in zip(*M)]
    def eval_weights(A,T):
        w={}
        for t in sorted(T,key=size):
            b=[[F(sum(a*w[u][j] for j,a in row.items())) for row in A] for u in t]
            w[t]=[F(prod(v[i] for v in b)) for i in range(len(A))]
        return w
    def grid(t,v):
        a=Counter(t); b=Counter(v)
        return F(prod(powr(F(a[u]),m) for u,m in b.items()))
    raw,_=trees(p)
    # The original enumerator already identifies unordered children by
    # generation indices rather than tuple ordering. Canonicalize every
    # depth, not merely the outer list.
    def canon(t): return tuple(sorted(map(canon,t)))
    T=sorted(set(normal(t,q) if q else canon(t) for t in raw),key=lambda t:(height(t),size(t),t))
    A=[]
    for h in range(1+max(map(height,T))):
        old=len(A)
        if old: V=matinv([[grid(t,v) for v in T[:old]] for t in T[:old]])
        for t in [u for u in T if height(u)==h]:
            assert (h==0)==(old==0)
            if not old: A.append({})
            else:
                b=[F(Counter(t)[u]) for u in T[:old]]
                a=vecmat(b,V)
                A.append({i:v for i,v in enumerate(a) if v})
    assert len(A)==len(T)
    assert all(height(T[j])<height(T[i]) for i,row in enumerate(A) for j in row)
    w=eval_weights(A,T)
    for i,t in enumerate(T):
        for v in T: assert w[v][i]==grid(t,v),(p,mod,q,t,v,w[v][i],grid(t,v))
    if q:
        R=sorted(set(map(canon,raw)),key=size)
        wr=eval_weights(A,R)
        assert all(wr[t]==w[normal(t,q)] for t in R)
    M=[[w[v][i] for v in T] for i in range(len(T))]
    V=matinv(M)
    f=[F(i*i-3*i+5) for i in range(len(T))]
    assert vecmat(vecmat(f,V),M)==f
    if not mod: assert all(unit(F(x.denominator)) for r in A for x in r.values())
    print(f"p={p}, ring={'Qloc' if not mod else 'Z/'+str(mod)}, q={q}, stages={len(T)}, grid coordinates={len(T)**2}")

for p,mod in ((1,0),(4,0),(5,0),(6,0),(7,0),(2,4),(3,9),(5,25),(6,49),(5,35),(5,385),(7,121)):
    run(p,mod)
for p,q in ((6,2),(7,2),(6,3),(7,3),(6,5)):
    run(p,q,q)

# A grid beyond the factorial-unit case: R=Z/4[z]/(z^2+z+1)
# is local nonreduced, with residue F4. 3! is not a unit,
# but 0,1,z,1+z have pairwise unit differences.
class E:
    def __init__(self,a=0,b=0):
        self.a=a%4; self.b=b%4
    @staticmethod
    def coerce(x): return x if isinstance(x,E) else E(x)
    def __add__(self,x):
        x=E.coerce(x)
        return E(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self): return E(-self.a,-self.b)
    def __sub__(self,x): return self+-E.coerce(x)
    def __rsub__(self,x): return E.coerce(x)+-self
    def __mul__(self,x):
        x=E.coerce(x)
        a,b,c,d=self.a,self.b,x.a,x.b
        return E(a*c-b*d,a*d+b*c-b*d)
    __rmul__=__mul__
    def __pow__(self,n):
        out=E(1)
        for _ in range(n): out=out*self
        return out
    def __bool__(self): return self.a!=0 or self.b!=0
    def __eq__(self,x):
        x=E.coerce(x)
        return (self.a,self.b)==(x.a,x.b)
    def inv(self):
        for a in range(4):
            for b in range(4):
                v=E(a,b)
                if self*v==1: return v
        raise ValueError("nonunit")
    def isunit(self): return self.a%2!=0 or self.b%2!=0

def check_noninteger():
    p=4
    raw,_=trees(p)
    def canon(t): return tuple(sorted(map(canon,t)))
    T=sorted(set(map(canon,raw)),key=lambda t:(height(t),size(t),t))
    x=[E(0),E(1),E(0,1),E(1,1)]
    assert not E(factorial(p-1)).isunit()
    assert all((x[i]-x[j]).isunit() for i in range(p) for j in range(i))
    def grid(t,v):
        a=Counter(t); b=Counter(v)
        return prod(x[a[u]]**n for u,n in b.items())
    def inv(M):
        n=len(M)
        w=[list(row)+[E(i==j) for j in range(n)] for i,row in enumerate(M)]
        for j in range(n):
            k=next(k for k in range(j,n) if E.coerce(w[k][j]).isunit())
            w[j],w[k]=w[k],w[j]
            v=E.coerce(w[j][j]).inv()
            w[j]=[a*v for a in w[j]]
            for i in range(n):
                if i!=j:
                    a=w[i][j]
                    w[i]=[b-a*c for b,c in zip(w[i],w[j])]
        assert all(w[i][j]==(i==j) for i in range(n) for j in range(n))
        return [r[n:] for r in w]
    def vecmat(v,M): return [sum(a*b for a,b in zip(v,col)) for col in zip(*M)]
    A=[]
    for h in range(1+max(map(height,T))):
        n=len(A)
        V=inv([[grid(t,v) for v in T[:n]] for t in T[:n]]) if n else []
        for t in [u for u in T if height(u)==h]:
            a=vecmat([x[Counter(t)[u]] for u in T[:n]],V) if n else []
            A.append({i:v for i,v in enumerate(a) if v})
    for diagonal in (E(0),E(0,1),E(2)):
        B=[{**row,i:diagonal} for i,row in enumerate(A)]
        w={}
        for t in sorted(T,key=size):
            fs=[[sum(a*w[u][j] for j,a in row.items()) for row in B] for u in t]
            w[t]=[prod(v[i] for v in fs) for i in range(len(B))]
        if not diagonal:
            assert all(w[v][i]==grid(t,v) for i,t in enumerate(T) for v in T)
        M=[[w[v][i] for v in T] for i in range(len(T))]
        V=inv(M)
        f=[E(i,i*i) for i in range(len(T))]
        assert vecmat(vecmat(f,V),M)==f
    print(f"p={p}, ring=(Z/4)[z]/(z^2+z+1), noninteger grid, 3! nonunit, stages={len(A)}, three diagonals")
check_noninteger()
