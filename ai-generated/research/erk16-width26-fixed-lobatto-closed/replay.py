from fractions import Fraction as Q
from itertools import combinations,permutations
D=1<<768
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
    for _ in range(620):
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
    for p in permutations(range(len(M))):
        sign=(-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
        prod=const(sign)
        for i,j in enumerate(p):
            prod=mul(prod,M[i][j])
        z=add(z,prod)
    return z

from itertools import permutations
def polyadd(A,B):
    return [add(A[i] if i<len(A) else const(0),B[i] if i<len(B) else const(0))
            for i in range(max(len(A),len(B)))]
def polymul(A,B):
    C=[const(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]=add(C[i+j],mul(a,b))
    return C
def polyneg(A):return [neg(a) for a in A]
def polysub(A,B):return polyadd(A,polyneg(B))
def has_nonzero_two_moment_guard(M):
    return any(nonzero(sub(mul(M[k],M[k+2]),mul(M[k+1],M[k+1])))
               for k in range(len(M)-2))
def pdet(M):
    z=[const(0)]
    for p in permutations(range(len(M))):
        sign=(-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
        prod=[const(sign)]
        for i,j in enumerate(p): prod=polymul(prod,M[i][j])
        z=polyadd(z,prod)
    return z
def bigness(a):
    return min(abs(a[0]),abs(a[1])) if nonzero(a) else 0
def det_nonzero(M):
    n=len(M)
    for i in range(n):
        piv=max(range(i,n),key=lambda j:bigness(M[j][i]))
        if not nonzero(M[piv][i]): return False
        M[i],M[piv]=M[piv],M[i]
        for j in range(i+1,n):
            if M[j][i]==const(0): continue
            rat=div(M[j][i],M[i][i])
            for k in range(i+1,n):
                M[j][k]=sub(M[j][k],mul(rat,M[i][k]))
            M[j][i]=const(0)
    return True
def resultant_nonzero(A,B):
    m,n=len(A)-1,len(B)-1
    M=[]
    for j in range(n):
        M.append([const(0)]*j+A+[const(0)]*(n-1-j))
    for j in range(m):
        M.append([const(0)]*j+B+[const(0)]*(m-1-j))
    return det_nonzero(M)
def affine(M,k):return [M[k+1],neg(M[k])]

def ps(A,v):return [mul(a,v) for a in A]
def prod(pss):
    Q=[const(1)]
    for A in pss:Q=polymul(Q,A)
    return Q
def acol(M,i):
    return ps(pdet([u[:i]+u[i+1:] for u in M]),const((-1)**i))
def reduce_mod(P,F):
    P=P[:]
    n=len(F)-1
    while len(P)>n:
        f=div(P[-1],F[-1]); out=len(P)-len(F)
        for k in range(n):
            P[out+k]=sub(P[out+k],mul(f,F[k]))
        P.pop()
    return P
def l4(T,i):
    a=nodes[T[i]]
    z=const(1)
    for j,b in enumerate(T):
        if i!=j:z=mul(z,sub(a,nodes[b]))
    return div(const(1),z)

counts=[0,0,0,0,0]
bad=[]
for T in combinations(range(1,8),3):
    H4=(0,)+T
    for a4,a5 in permutations([j for j in range(1,8) if j not in T],2):
        A=T+(a4,a5); B=A[:4]; C=A[:3]+A[4:]
        H5=H4+(a4,)
        H6=(0,)+A
        M4=[raw(H4,a,4) for a in B]
        M5=[raw(H5,a,3) for a in C]
        ratio=[div(sub(nodes[a],nodes[a4]),sub(nodes[a],nodes[a5])) for a in T]
        R=[[affine(u,k) for u in M4] for k in range(3)]
        D5=[polymul([v],polysub(polymul(affine(M5[-1],1),affine(u,0)),
                                polymul(affine(M5[-1],0),affine(u,1))))
                      for v,u in zip(ratio,M5[:3])]+[[const(0)]]
        F=pdet(R+[D5])
        counts[0]+=5
        if not all(has_nonzero_two_moment_guard(M) for M in M4+[M5[-1]]):
            bad.append(('first-head guard',A))
        counts[1]+=1
        if not nonzero(F[-1]):
            bad.append(('leading',A));continue
        for b in A:
            counts[2]+=1
            J=raw((0,)+A,b,2)
            if not nonzero(J[0]):
                bad.append(('six-open denominator',A,b))
            else:
                Z=div(J[1],J[0])
                value=const(0)
                for f in reversed(F):value=add(mul(value,Z),f)
                if not nonzero(value):bad.append(('six-open live close',A,b))
        D6=[]
        for i,a in enumerate(T):
            E=polymul([sub(nodes[a],nodes[a4])],affine(raw(H6,a,2),0))
            for b in T:
                if a!=b:E=polymul(E,[neg(nodes[b]),const(1)])
            D6.append(E)
        D6.append([const(0)])
        counts[3]+=1
        if not resultant_nonzero(F,pdet(R+[D6])):
            bad.append(('early dead closure resultant',A))
        V=[acol(R,i) for i in range(4)]
        if not any(resultant_nonzero(F,u) for u in V):
            bad.append(('rank',A));continue
        S=polyadd(polymul(affine(M5[-1],0),affine(M5[-1],0)),
                  polymul(affine(M5[-1],1),affine(M5[-1],1)))
        u5=[const(0)]
        for i in range(3):
            inner=polyadd(polymul(affine(M5[-1],0),affine(M5[i],0)),
                          polymul(affine(M5[-1],1),affine(M5[i],1)))
            u5=polysub(u5,ps(polymul(V[i],inner),ratio[i]))
        U5=[ps(polymul(S,V[i]),ratio[i]) for i in range(3)]+[u5]
        A4=[const(0)]
        A5=[const(0)]
        for u,a in zip(V,B): A4=polyadd(A4,ps(u,raw(H5,a,1)[0]))
        for u,a in zip(U5,C): A5=polyadd(A5,ps(u,raw(H5,a,1)[0]))
        Dens=[polymul(u,[nodes[a],const(-1)]) for u,a in zip(V,B)]
        B4=[const(0)]
        B5=[const(0)]
        for j,a in enumerate(B):
            subset=(0,)+tuple(x for x in B if x!=a)
            C4=[const(0)]
            C5=[const(0)]
            for u,x in zip(V,B): C4=polyadd(C4,polymul(u,affine(raw(subset,x,2),0)))
            for u,x in zip(U5,C): C5=polyadd(C5,polymul(u,affine(raw(subset,x,2),0)))
            coeff=l4(B,j)
            M=ps(prod(Dens[:j]+Dens[j+1:]),mul(coeff,coeff))
            B4=polyadd(B4,polymul(M,C4))
            B5=polyadd(B5,polymul(M,C5))
        V9=reduce_mod(polysub(polymul(A4,B5),polymul(A5,B4)),F)
        counts[4]+=1
        if not resultant_nonzero(F,V9):bad.append(('A(Cw)',A))
print('head guards, opening patterns, six-open live closes, dead-close resultants, final resultants:',counts)
print('failures:',len(bad))
assert counts==[2100,420,2100,420,420]
assert not bad,bad
