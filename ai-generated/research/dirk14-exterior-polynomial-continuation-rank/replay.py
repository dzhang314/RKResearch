# Exact examples of the rank and residual-space identities over the rationals.
from fractions import Fraction as Q
def trim(a):
 while a and a[-1]==0:a.pop()
 return a
def add(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,v):return trim([x*v for x in a])
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
 q=[0]*(len(a)+len(b))
 for i,c in enumerate(a):
  for j,d in enumerate(b):q[i+j]+=c*d
 return trim(q)
def I(a):return trim([Q(0)]+[c/Q(i+1) for i,c in enumerate(a)])
def E(a,x):
 s=Q(0)
 for t in a[::-1]:s=s*x+t
 return s
def div(a,b):
 a=a[:];q=[Q(0)]*max(0,len(a)-len(b)+1)
 for i in reversed(range(len(q))):
  q[i]=a[i+len(b)-1]/b[-1]
  for j,e in enumerate(b):a[i+j]-=e*q[i]
 return trim(q),trim(a)
def quo(a,b):
 q,r=div(a,b);assert not r;return q
def hull(s):
 a=[Q(1)]
 for t in s:a=mul(a,[-t,Q(1)])
 return a
def ip(s,v):
 a=[]
 for i,z in enumerate(s):
  h=hull(s[:i]+s[i+1:]); a=add(a,scale(h,v[i]/E(h,z)))
 return a
def monic(a):return scale(a,1/a[-1]) if a else []
def gcd(a,b):
 while b: a,b=b,div(a,b)[1]
 return monic(a)
def der(a):return trim([i*c for i,c in enumerate(a) if i])
def echelon(cols):
    basis={}
    for col in cols:
        r=col[:]
        for k,h in sorted(basis.items(),reverse=True):
            if k<len(r):r=sub(r,scale(h,r[k]))
        if r:basis[len(r)-1]=monic(r)
    return basis
def power(p,n):
    a=[Q(1)]
    for _ in range(n):a=mul(a,p)
    return a
def test(ss,m,roots):
    n=len(ss)
    X=[Q(0),Q(1)]; f=power(X,m)
    for root,k in roots:f=mul(f,power([-Q(root),Q(1)],k))
    d=len(f)-1; P=hull([Q(0)]+ss)
    assert d<=n and all(E(f,s) for s in ss)
    def residual(q):
        prim=I(mul(f,q))
        psi=ip(ss,[-E(prim,s)/E(f,s) for s in ss])
        return quo(add(prim,mul(f,psi)),P)
    rad=quo(f,gcd(f,der(f))); h=len(rad)-1
    rs=[residual(power(X,k)) for k in range(n-1)]
    bs=echelon(rs)
    assert len(bs)==h-1
    for j in range(n-h):
        S=mul(rad,power(X,j))
        q=quo(der(mul(f,S)),f)
        assert len(q)<=n-1 and not residual(q)
    if d==m:
        assert not bs
    elif all(k==1 for _,k in roots):
        assert sorted(bs)==list(range(m-1,d-1))
        for k in range(m-1,d-1):
            goal=power(X,k)
            for j,t in sorted(bs.items(),reverse=True):
                if j<len(goal):goal=sub(goal,scale(t,goal[j]))
            assert not goal
    return n,d,m,h,len(bs)
cases=[
 ([1,-2,3,7],1,[(4,1),(5,1),(2,1)]),
 ([1,-2,3,7],2,[(4,1),(5,1)]),
 ([1,-2,3,7],3,[(4,1)]),
 ([1,-2,3,7],1,[(4,2),(5,1)]),
 ([1,-2,3,7],4,[]),
 ([1,-2,3],1,[(4,1)]),
 ([1,-2,3,4,9,14],2,[(5,1),(6,1),(12,1),(11,1)]),
 ([1,-2,3,4,9,14],2,[(5,3),(6,1)]),
 ([1,-2],1,[(4,1)]),
]
for s,m,rs in cases:
 print(*test(list(map(Q,s)),m,rs))
