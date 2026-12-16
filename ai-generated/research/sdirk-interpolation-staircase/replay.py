from functools import lru_cache
from math import prod, factorial, gcd

def addpoly(a,b,M):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%M
    return c

def card(clocks,M):
    out=[]
    for x in clocks:
        c=[1]; d=1
        for y in clocks:
            if x!=y:
                c=addpoly(c,[-y,1],M); d=d*(x-y)%M
        out.append([z*pow(d,-1,M)%M for z in c])
    return out
def ev(poly,x): return sum(c*x**k for k,c in enumerate(poly))

def tableau(p,diag,M):
    rows=[{0:diag}]; prev=[0]; C=[diag]
    if p==1:
        rows.append({0:-diag,1:diag}); C.append(0); return rows,C,[0,1]
    for d in range(2,p+1):
        cards=card([C[i] for i in prev],M)
        new=[]
        for x in range(d+(d==p)):
            i=len(rows); a={i:diag}
            for j,L in zip(prev,cards):
                a[j]=(sum(co*x**(k+1)*pow(k+1,-1,M) for k,co in enumerate(L))-diag*ev(L,x))%M
            assert sum(a.values())%M==x%M
            C.append(x); rows.append(a); new.append(i)
        prev=new
    b=[0]*len(rows)
    for i,L in zip(prev,card([C[i] for i in prev],M)):
        b[i]=sum(co*pow(k+1,-1,M) for k,co in enumerate(L[:-1]))%M
    return rows,C,b

def trees(p):
    pool=[(1,())]; counts=[0,1]
    for n in range(2,p+1):
        def forest(left,lo):
            if left==0:
                yield ()
            else:
                for j in range(lo,len(pool)):
                    m,t=pool[j]
                    if m>left: break
                    for rest in forest(left-m,j): yield (t,*rest)
        new=[(n,t) for t in forest(n-1,0)]
        counts.append(len(new)); pool.extend(new)
    assert counts==[0,1,1,2,4,9,20,48,115,286,719][:p+1]
    return pool

@lru_cache(None)
def tf(t):
    return (1+sum(tf(u)[0] for u in t), (1+sum(tf(u)[0] for u in t))*prod(tf(u)[1] for u in t))

trials=identities=0
for p in range(1,10):
    for M in [2,3,5,7,11,13,25,49,121,169,35,143]:
      if gcd(M,factorial(p))!=1: continue
      for diag in {1,M//min(q for q in range(2,M+1) if M%q==0),M-1}:
        A,C,b=tableau(p,diag,M)
        assert len(A)==p*(p+1)//2+1
        assert all(row[i]==diag and all(j<=i for j in row) for i,row in enumerate(A))
        @lru_cache(None)
        def phi(t):
            return [prod(sum(a*phi(u)[j] for j,a in row.items()) for u in t)%M for row in A]
        for _,t in trees(p):
            assert (tf(t)[1]*sum(w*v for w,v in zip(b,phi(t))))%M==1
            identities+=1
        assert ((p+1)*sum(w*x**p for w,x in zip(b,C))-1)%M==M-1
        trials+=1
print(trials,identities,'cleared next bush never holds')
