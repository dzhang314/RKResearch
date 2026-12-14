"""Exact rational polynomial/moment tests and outward-rounded gamma ledger."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a
def der(a):
    return [i*x for i,x in enumerate(a) if i]
def integral(a):
    return sum(x/F(j+1) for j,x in enumerate(a))
def add(a,b):
    t=[F(0)]*max(len(a),len(b))
    for v in (a,b):
        for j,x in enumerate(v): t[j]+=x
    return trim(t)
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return trim(c)
def scale(a,x):return trim([F(x)*y for y in a])
def rem(a,b):
    while len(a)>=len(b):
        a=add(a,[0]*(len(a)-len(b))+scale(b,-a[-1]/b[-1]))
    return a
def ev(a,x):
    y=0
    for z in a[::-1]: y=y*x+z
    return y
def poly(n,e):
    return [F((-1)**k*comb(n,k)*comb(n+k+e,k)) for k in range(n+1)]
def sturm(a):
    s=[a,der(a)]
    while len(s[-1])>1:
        r=scale(rem(s[-2],s[-1]),-1)
        assert r
        s.append(r)
    return s
def changes(s,x):
    zz=[(z>0) for P in s if (z:=ev(P,x))]
    return sum(x!=y for x,y in zip(zz,zz[1:]))
def isolate(n,e):
    a=poly(n,e); s=sturm(a)
    num=lambda l,r:changes(s,l)-changes(s,r)
    assert num(F(0),F(1))==n
    lo=F(0); hi=F(1)
    for _ in range(80):
        mid=(lo+hi)/2
        if not ev(a,mid):
            q=F(1,2**78)
            if num(lo,mid-q)>0:hi=mid-q
            else:lo,hi=mid-q,mid+q;break
        elif num(lo,mid):hi=mid
        else:lo=mid
    assert num(F(0),lo)==0 and num(lo,hi)==1
    return lo,hi
def quad_test(n,e):
    r=poly(n,e)
    z=[F(1)]
    for j in range(n+e):
        z=mul(z,[1,-1])
    z=[F(0)]*n+z
    for j in range(n):z=der(z)
    assert scale(z,F(1,factorial(n)))==(mul(r,[1,-1]) if e else r)
    nodal=mul(r,[1,-1]) if e else r
    assert all(integral([0]*k+nodal)==0 for k in range(n))
    # Quadrature equals integral of all degree-<n+e remainders; verify exactness
    # and first missed monomial via algebra over Q independent of numerical roots.
    degree=2*n+e-1
    for k in range(degree+1):
        assert integral(rem([F(0)]*k+[F(1)],nodal))==F(1,k+1)
    assert integral(rem([F(0)]*(degree+1)+[F(1)],nodal))!=F(1,degree+2)
    if e:
        assert ev(r,F(1))==(-1)**n*(n+1)
        assert integral(r)/ev(r,F(1))==F(1,(n+1)**2)
    lo,hi=isolate(n,e)
    assert lo>=F(1,2*(n+1)*(n+2))
    if not e:assert hi<=F(2,n*(n+1))
    return lo,hi
def floorlog(x):
    if x>1:
        e=0
        while x>=10:
            e+=1;x/=10
    else:
        e=0
        while x<1:
            e-=1;x*=10
    return e,x
def rounded(x,s,up):
    e,x=floorlog(x)
    a=x*10**(s-1)
    m=(a.numerator+a.denominator-1)//a.denominator if up else a.numerator//a.denominator
    if m==10**s:m//=10;e+=1
    return str(m)[0]+'.'+str(m)[1:]+f'e{e:+d}'

def model_tests():
    # Independent root-product recurrence for the integrated polynomial model.
    from check_positive_diagonal_prefix import tree_types
    total=0
    for p in range(5,10):
        T,order=tree_types(p+1,False)
        n=p//2
        gg=poly(n,0)
        rr=mul(poly(n,1),[1,-1])
        out=gg if p%2==0 else rr
        vals=[]
        # Cardinal quotient gives the exact quadrature, not point samples.
        # Every interior local rule and their convex mixture have the same
        # degree-≤p−2 moments after the desired endpoint is restored.
        moms_g=[integral(rem([F(0)]*k+[F(1)],gg)) for k in range(p-1)]
        moms_r=[integral(rem([F(0)]*k+[F(1)],rr)) for k in range(p-1)]
        for v,t in enumerate(T):
            if order[v]>p:break
            def push(u,q):
                Q=vals[u]
                local=[(x*moms_g[j],x*moms_r[j]) for j,x in enumerate(Q)]
                # Independently test degrees without using the target factorial.
                assert all(a==b for a,b in local)
                return [F(0)]+[a for a,b in local]
            X=[F(1)]
            for u in t:X=mul(X,push(u,F(1,2)))
            r=integral(rem(X,out))
            vals.append(X)
            total+=1
            # Tree factorial rebuilt separately from the actual tree.
            def fac(v):return order[v]*prod(fac(u) for u in T[v])
            assert r==F(1,fac(v))
        assert integral(rem([F(0)]*p+[F(1)],out))!=F(1,p+1)
    print(f"checked {total} model-root outputs with both exact local quadratures")

if __name__=='__main__':
    iv={n:quad_test(n,0) for n in range(1,33)}
    for n in range(1,33):quad_test(n,1)
    model_tests()
    print("checked 64 Rodrigues identities, exact quadrature degrees, and first-root isolations")
    print("p | sufficient gamma (round down) | necessary gamma (round up) | old bound (round up)")
    for p in [5,6,7,8,9,10,12,14,16,18,20,24,32,64]:
        n=p//2
        lower=F(1,(n+1)**2* (2*(n+1)*(n+2))**(p-1))
        upper=iv[n][1]*prod(iv[j//4][1] for j in range(4,p))
        old=F(1,3*(2*((p-2)//2)+2))
        print(f'{p} | {rounded(lower,4,False)} | {rounded(upper,4,True)} | {rounded(old,4,True)}')
