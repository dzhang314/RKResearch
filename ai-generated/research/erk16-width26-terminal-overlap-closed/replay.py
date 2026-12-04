from fractions import Fraction as Q
from itertools import combinations,permutations
D=1<<192
def up(a,b):
    return -((-a)//b)
def alg(t):
    return 715*t**6-1001*t**4+385*t*t-35
def const(x):
    q=Q(x)
    return q.numerator*D//q.denominator,up(q.numerator*D,q.denominator)
def root(a,b):
    a,b=Q(a,1000),Q(b,1000)
    assert alg(a)!=0 and alg(b)!=0
    sa=alg(a)>0
    assert sa != (alg(b)>0)
    for _ in range(150):
        c=(a+b)/2
        if (alg(c)>0)==sa:a=c
        else:b=c
    return const(a)[0],const(b)[1]
def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def neg(u):
    return -u[1],-u[0]
def sub(u,v):
    return add(u,neg(v))
def mul(u,v):
    aa=tuple(x*y for x in u for y in v)
    return min(aa)//D,up(max(aa),D)
def scale(u,q):
    return mul(u,const(q))
def nonzero(u):
    return u[0]>0 or u[1]<0
def div(u,v):
    assert nonzero(v)
    return mul(u,(D*D//v[1],up(D*D,v[0])))
def mulfac(p,a,b):
    out=[const(0)]*(len(p)+1)
    for i,x in enumerate(p):
        out[i]=add(out[i],mul(x,b))
        out[i+1]=add(out[i+1],mul(x,a))
    return out
roots=[root(363,364),root(677,678),root(899,900)]
nodes=[const(0)]+[scale(add(const(1),neg(x)),Q(1,2)) for x in roots[::-1]]+[const(Q(1,2))]+[scale(add(const(1),x),Q(1,2)) for x in roots]
def moments(S,a,n):
    p=[const(1)]
    for i in S:
        p=mulfac(p,nodes[a],neg(nodes[i]))
    out=[]
    for k in range(n):
        z=const(0)
        for j,x in enumerate(p):
            z=add(z,scale(x,Q(1,j+k+1)))
        out.append(z)
    return out

from functools import lru_cache
def power(a,j):
    z=const(1)
    for _ in range(j): z=mul(z,a)
    return z
@lru_cache(None)
def raw(S,a,n):
    return [mul(z,power(nodes[a],k+1)) for k,z in enumerate(moments(S,a,n))]
def hasguard(M):
    return any(nonzero(sub(mul(M[k],M[k+2]),mul(M[k+1],M[k+1]))) for k in range(len(M)-2))
def form(M,k,chi):
    return sub(M[k+1],mul(chi,M[k]))
def det(M):
    from itertools import permutations
    z=const(0)
    for p in permutations(range(4)):
        sign=(-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
        prod=const(sign)
        for i,j in enumerate(p):
            prod=mul(prod,M[i][j])
        z=add(z,prod)
    return z
counts=[0,0,0,0]
bad=[]
for T in combinations(range(1,8),3):
    H4=(0,)+T
    for a4,a5 in permutations([j for j in range(1,8) if j not in T],2):
        A=T+(a4,a5)
        H5=H4+(a4,)
        M4=[raw(H4,a,4) for a in A[:4]]
        M5=[raw(H5,a,3) for a in A[:3]+A[4:]]
        counts[0]+=5
        if not all(hasguard(u) for u in M4+[M5[-1]]):bad.append(('nonzero heads',A))
        ratio=[div(sub(nodes[a],nodes[a4]),sub(nodes[a],nodes[a5])) for a in T]
        def F(chi):
            R=[[form(u,k,chi) for u in M4] for k in range(3)]
            R.append([mul(v,sub(mul(form(M5[-1],1,chi),form(u,0,chi)),
                                mul(form(M5[-1],0,chi),form(u,1,chi))))
                      for v,u in zip(ratio,M5[:3])]+[const(0)])
            return det(R)
        counts[1]+=1
        if not nonzero(F(const(1))):bad.append(('root at terminal clock',A))
        counts[3]+=1
        for b in A:
            counts[2]+=1
            J=raw((0,)+A,b,2)
            if not nonzero(J[0]) or not nonzero(F(div(J[1],J[0]))):
                bad.append(('six-source close',A,b))
print(counts, 'bad',len(bad)); print(*bad[:15],sep='\n')
assert counts == [2100,420,2100,420]
assert not bad,bad
