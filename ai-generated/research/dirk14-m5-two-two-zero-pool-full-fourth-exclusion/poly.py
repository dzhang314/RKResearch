"""Small stdlib univariate finite polynomial arithmetic for exact receipts."""
from math import comb, isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
G=(0,*D)
GP=tuple(i*G[i] for i in range(1,8))
L7=tuple((-1)**(7+i)*comb(7,i)*comb(7+i,i) for i in range(8))
PRIMES=(1237,1361,202751,202987)

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def inv(x,p):
    x%=p
    assert x
    return pow(x,-1,p)

def ev(a,x,p):
    y=0
    for z in reversed(a):
        y=(x*y+z)%p
    return y

def add(a,b,p):
    return trim(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p
                for i in range(max(len(a),len(b))))

def scale(a,s,p):
    return trim(x*s%p for x in a)

def mul(a,b,p):
    if not a or not b:
        return []
    c=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b):
            c[j+k]+=v*w
    return trim(x%p for x in c)

def product(items,p):
    a=[1]
    for b in items:
        a=mul(a,b,p)
    return a

def divrem(a,b,p):
    assert b
    a=list(a)
    k=inv(b[-1],p)
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        s=len(a)-len(b)
        u=a[-1]*k%p
        q[s]=u
        for j,bj in enumerate(b):
            a[j+s]=(a[j+s]-u*bj)%p
        a=trim(a)
    return trim(q),a

def norm(a,p):
    return scale(a,inv(a[-1],p),p) if a else []

def gcd(a,b,p):
    while b:
        a,b=b,divrem(a,b,p)[1]
    return norm(a,p)

def resultant(a,b,p):
    if not a or not b:
        return 0
    v=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1
        r=divrem(a,b,p)[1]
        if not r:
            return 0
        v=v*(-1 if m*n%2 else 1)*pow(b[-1],m-len(r)+1,p)%p
        a,b=b,r
    return v*pow(b[0],len(a)-1,p)%p

def grid(p):
    assert p>14 and all(p%n for n in range(2,isqrt(p)+1))
    roots=tuple(x for x in range(p) if not ev(D,x,p))
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert scale(product(([-x,1] for x in roots),p),429,p)==[v%p for v in D]
    assert all((1-x)%p in roots for x in roots)
    beta={r:inv(56*ev(L7,r,p)**2,p) for r in (0,1,*roots)}
    assert all(sum(b*pow(r,j,p) for r,b in beta.items())%p==inv(j+1,p)
               for j in range(14))
    return roots,beta

def signed_constants(a,roots,p):
    rs=tuple(r for r in roots if r!=a)
    assert len(rs)==5
    c={r:ev(L7,r,p)*inv(prod(r-v for v in rs if v!=r),p)%p for r in rs}
    return rs,c

def tap_constants(r,s,beta,p):
    """B on forward abscissae r,s, retaining the exact reverse y1,y2 order."""
    a,b=1-r,1-s
    assert (2*a-b)%p and (2*b-a)%p
    u=a**3*beta[r]*ev(GP,r,p)%p
    v=b**3*(2*a-b)*inv(2*b-a,p)*beta[s]*ev(GP,s,p)%p
    return u,v
