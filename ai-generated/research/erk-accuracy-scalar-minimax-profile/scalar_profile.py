"""Compressed scalar autonomous principal coefficients: exact rational/ball algebra.

A monomial is the sorted tuple of positive derivative orders, i.e. an
integer partition of its weighted degree.  The value f(0)=1 is fixed.
The sign of any exact coefficient is kept, including cancellation.
"""
import math
from functools import cache
from collections import defaultdict
import gmpy2 as g
from flint import arb,ctx,fmpq
Q=g.mpq

def nonzero(x):
    return not x.is_zero() if isinstance(x,arb) else bool(x)

def rat(x):return Q(str(x))

def cv(x):return arb(fmpq(str(Q(x))))

def endpoints(x):return tuple(map(str,(x.lower().fmpq(),x.upper().fmpq())))if isinstance(x,arb)else (str(x),str(x))

def from_endpoints(x):return cv(x[0]).union(cv(x[1]))

@cache
def prodkey(a,b):return tuple(sorted(a+b))

def accumulate(P,R,c):
    if nonzero(c):
        for m,a in R.items():P[m]=P.get(m,0)+c*a

def clean(P):return {m:a for m,a in P.items()if nonzero(a)}

def multiply(P,R):
    V={}
    for m,a in P.items():
        for n,b in R.items():
            k=prodkey(m,n);V[k]=V.get(k,0)+a*b
    return clean(V)

def compose(U,p,one,zero,scaled=False):
    """f(U(h)), where U has zero constant term, f^(k)(0)=a_k."""
    F=[{}for _ in range(p+1)];F[0][()]=one
    # W[d] is the coefficient of h^d in U^k, initially k=1.
    W=[r.copy()for r in U]
    for k in range(1,p+1):
        fac=1 if scaled else math.factorial(k)
        for d in range(k,p+1):
            for m,a in W[d].items():
                t=prodkey(m,(k,));F[d][t]=F[d].get(t,zero)+a/fac
        if k<p:
            X=[{}for _ in range(p+1)]
            for d in range(k+1,p+1):
                for j in range(1,d-k+1):accumulate(X[d],multiply(U[j],W[d-j]),one)
                X[d]=clean(X[d])
            W=X
    return list(map(clean,F))

def flow(p,one,zero):
    """Formal solution through grade p+1; no tableau or trees."""
    Y=[{}for _ in range(p+2)];Y[1][()]=one
    W=[[{}for _ in range(p+1)]for _ in range(p+1)]
    for d in range(1,p+1):
        W[1][d]=Y[d]
        F={}
        for k in range(1,d+1):
            if k>1:
                for i in range(1,d-k+2):
                    accumulate(W[k][d],multiply(Y[i],W[k-1][d-i]),one)
                W[k][d]=clean(W[k][d])
            fac=math.factorial(k)
            for m,a in W[k][d].items():
                t=prodkey(m,(k,));F[t]=F.get(t,zero)+a/fac
        Y[d+1]=clean({m:a/(d+1)for m,a in F.items()})
    return Y

def output(A,b,p,one,zero,scaled=False):
    """Formal direct Butcher one-step solution through grade p+1."""
    K=[]
    for i,row in enumerate(A):
        assert len(row)==i
        y=[{}for _ in range(p+1)]
        for j,a in enumerate(row):
            if nonzero(a):
                for d in range(1,p+1):accumulate(y[d],K[j][d-1],a)
        K.append(compose(list(map(clean,y)),p,one,zero,scaled=scaled))
    ans=[{}for _ in range(p+2)]
    for a,Kj in zip(b,K):
        if nonzero(a):
            for d in range(1,p+2):accumulate(ans[d],Kj[d-1],a)
    return list(map(clean,ans))

def defect(A,b,p,interval=False):
    zero,one=(arb(0),arb(1))if interval else(Q(0),Q(1))
    U,Y=output(A,b,p,one,zero),flow(p,one,zero)
    R=[]
    for d in range(p+2):
        r=U[d].copy();accumulate(r,Y[d],-one);R.append(clean(r))
    assert all(not r or(interval and all(a.contains(0)for a in r.values()))for r in R[:p+1])
    assert all(sum(m)==p for m in R[p+1])
    return R[p+1],max([0.]+[float(a.rad().upper())for r in R[:p+1]for a in r.values()])if interval else 0.

@cache
def profile(t):
    return ()if not t else tuple(sorted((len(t),)+sum((profile(u)for u in t),())))

def group_trees(T,p,core):
    W=core.weights(T,p+1)
    ans={};n=p+1;L=Q(0);L2=Q(0);rel=Q(0)
    for w,t in zip(W[-1],core.trees(n)):
        a=(w-Q(1,core.fac(t)))/core.sym(t);m=profile(t)
        ans[m]=ans.get(m,0)+a;L+=abs(a);L2+=a*a;rel=max(rel,abs(w*core.fac(t)-1))
    return clean(ans),L,L2,rel

def full_jet_eval(R,p,a):
    """Evaluate at arbitrary f(0),...,f^(p)(0), not just the unit cube."""
    return sum(v*a[0]**(p+1-len(m))*math.prod(a[k]for k in m)for m,v in R.items())

def parity(m):
    # a_1>=0 wlog by reversing odd-derivative signs; here simply take a1=+1.
    b=0
    for k in m:
        if k>1:b^=1<<(k-2)
    return b

def walsh(R,p,interval):
    n=1<<max(0,p-1);z=[arb(0)if interval else Q(0)for _ in range(n)]
    for m,a in R.items():z[parity(m)]+=a
    d=1
    while d<n:
        for k in range(0,n,2*d):
            for j in range(k,k+d):
                x,y=z[j],z[j+d];z[j],z[j+d]=x+y,x-y
        d*=2
    if interval:
        l=max(abs(a).lower()for a in z);u=max(abs(a).upper()for a in z)
        imax=max(range(n),key=lambda i:abs(z[i]).lower())
        return l.union(u),imax
    imax=max(range(n),key=lambda i:abs(z[i]))
    return abs(z[imax]),imax

def sign_consistency(R,p,interval=False):
    """Solve common-sign alignment over F2, and retain an unsat witness subset."""
    basis={};keys=list(sorted(R));uncertain=[]
    for j,m in enumerate(keys):
        a=R[m]
        if interval and a.contains(0):
            if not a.is_zero():uncertain.append(j)
            continue
        s=int(a<0);mask=(parity(m)<<1)|1
        orig=1<<j
        while mask:
            k=mask.bit_length()-1
            if k not in basis:basis[k]=(mask,s,orig);break
            b,t,v=basis[k];mask^=b;s^=t;orig^=v
        if not mask and s:
            core=[list(keys[i])for i in range(len(keys))if orig>>i&1]
            assert len(core)>=2
            return {'status':'incompatible','witness':core,'uncertainCount':len(uncertain)}
    return {'status':'undecided-zero-signs'if uncertain else 'compatible','rank':len(basis),'uncertainCount':len(uncertain)}

class Elt:
    """Scaled integer basis element. No division in the scaled jet recurrence."""
    __slots__=('ring','v')
    def __init__(self,r,v):self.ring=r;self.v=tuple(v)
    def __bool__(self):return any(self.v)
    def __add__(self,o):
        if isinstance(o,int):
            if o==0:return self
            o=Elt(self.ring,self.ring.const(o))
        return Elt(self.ring,self.ring.add(self.v,o.v))
    __radd__=__add__
    def __mul__(self,o):
        if isinstance(o,int):return Elt(self.ring,self.ring.scale(self.v,o))
        return Elt(self.ring,self.ring.mul(self.v,o.v))
    __rmul__=__mul__
    def __truediv__(self,n):assert n==1;return self

def exact_grouped(ring,T,p):
    """Scale h by the common coefficient denominator and divide derivative
    variables by k!.  The entire direct-stage recurrence is then integral.
    Recover conventional signed grouped coefficients exactly in the algebra."""
    A,b=T;D=g.mpz(1)
    for row in A+(b,):
        for a in row:
            for x in a:D=g.lcm(D,Q(x).denominator)
    zero,one=(Elt(ring,r)for r in (ring.zero,ring.one))
    def cv0(a):return Elt(ring,tuple(g.mpz(x*D)for x in a))
    A=tuple(tuple(cv0(a)for a in row)for row in A);b=tuple(cv0(x)for x in b)
    Y=flow(p,Q(1),Q(0));U=output(A,b,p,one,zero,scaled=True)
    out={}
    for d in range(1,p+2):
        P={}
        for m in set(Y[d])|set(U[d]):
            a=U[d].get(m,zero);scale=D**d*math.prod(math.factorial(k)for k in m)
            v=ring.sub(tuple(Q(x,scale)for x in a.v),ring.const(Y[d].get(m,Q(0))))
            if any(v):P[m]=v
        if d<=p:assert not P,('lower scalar order',d,len(P))
        else:out=P
    assert all(sum(m)==p for m in out)
    return out

def group_algebra_trees(ring,T,p,core,algebra):
    """Independent rooted-tree grouping, exact in the same coefficient algebra."""
    D,W=algebra.exact_weights(ring,T,p+1)
    U={};n=p+1
    for a,t in zip(W[-1],core.trees(n)):
        r=ring.scale(ring.sub(tuple(Q(x,D**n)for x in a),ring.const(Q(1,core.fac(t)))),Q(1,core.sym(t)))
        m=profile(t);U[m]=ring.add(U.get(m,ring.zero),r)
    return {m:a for m,a in U.items()if any(a)}
