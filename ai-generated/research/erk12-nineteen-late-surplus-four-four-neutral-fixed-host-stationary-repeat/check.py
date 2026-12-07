"""Exact stationary offhost-repeat exclusion."""
from itertools import combinations
from functools import reduce
p=283

def tr(a):
    a=[v%p for v in a]
    while len(a)>1 and not a[-1]: a.pop()
    return a
def add(a,b):
    return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
               for i in range(max(len(a),len(b)))])
def sc(a,c): return tr([v*c for v in a])
def sub(a,b): return add(a,sc(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
def psum(xs): return reduce(add,xs,[0])
def pprod(xs): return reduce(mul,xs,[1])
def prod(xs): return reduce(lambda a,b:a*b%p,xs,1)
def inv(x): return pow(x%p,-1,p)
def ev(a,x): return reduce(lambda v,y:(v*x+y)%p,a[::-1],0)
def hull(xs): return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def J(f): return [0]+[v*inv(i+1)%p for i,v in enumerate(f)]
def der(a): return [a[i+1]*(i+1)%p for i in range(len(a)-1)]
def divide(a,b):
    a=tr(a)
    q=[0]*max(1,len(a)-len(b)+1)
    while any(a) and len(a)>=len(b):
        d=len(a)-len(b)
        k=a[-1]*inv(b[-1])%p
        q[d]=k
        a=sub(a,[0]*d+sc(b,k))
    return tr(q),a
def rem(a,b): return divide(a,b)[1]
def gcd(a,b):
    while any(b): a,b=b,rem(a,b)
    return sc(a,inv(a[-1]))


def norm(f,E):
    n=len(E)-1
    cols=[rem([0]*j+f,E) for j in range(n)]
    B=[[cols[j][i] if i<len(cols[j]) else 0 for j in range(n)]
       for i in range(n)]
    d=1
    for i in range(n):
        k=next((j for j in range(i,n) if B[j][i]),None)
        if k is None: return 0
        if k!=i:
            B[i],B[k]=B[k],B[i]
            d=-d%p
        v=B[i][i]
        d=d*v%p
        u=inv(v)
        for j in range(i+1,n):
            f=B[j][i]*u%p
            for l in range(i,n):
                B[j][l]=(B[j][l]-f*B[i][l])%p
    return d

R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(69,106,142,178,215) and 132%p and 0 not in R and 1 not in R
full=(0,1)+R
def omega(x):
    f=hull(y for y in full if y!=x)
    return ev(J(f),1)*inv(ev(f,x))%p

tail,ns=[],[]
for a in R:
    for kappa in R:
        if a==kappa: continue
        Q=(a,kappa)
        P=hull(r*inv(a)%p for r in R if r not in Q)
        E=[P[0],3*P[1],8*P[2],20]
        E=tr(E)
        assert len(E)==4 and E[-1]
        RR=[(1-r)%p for r in R if r not in Q]
        host=(1-kappa)%p
        PR=hull(RR)
        PRp=ev(PR,host); PRd=der(PR)
        assert host and PRp
        h2=host*host%p; h3=host*h2%p
        s1=sum(RR)%p
        s2=sum(r*t for r,t in combinations(RR,2))%p
        Z2=[(h3*(h2-host*s1+s2)-h2*PRp)%p,
            (h3*(host-s1)+9*host*PRp)%p,(h3-6*PRp)%p]
        A,B,C=Z2[2],Z2[1],Z2[0]
        assert A
        tail.append(A)
        ys=[(1-r)*inv(a)%p for r in RR]
        cs=[sc(mul([Y,-2],[Y,-2]),Y*Y*omega((1-r)%p)*r*r*(r-host)**2*ev(PRd,r))
            for r,Y in zip(RR,ys)]
        # Build G(Z) by summing pairs in the expanded determinant. Each C_i is
        # cs_i(S)*(rho_i-Z). All products have degree at most four in S.
        G=[[0],[0],[0]]
        for i,j,w in ((0,1,ys[1]-ys[0]),(0,2,ys[0]-ys[2]),(1,2,ys[2]-ys[1])):
            q=mul([RR[i],-1],[RR[j],-1])
            cij=sc(mul(cs[i],cs[j]),w)
            for k in range(3): G[k]=add(G[k],sc(cij,q[k]))
        r0=sub(G[0],sc(G[2],C*inv(A)))
        r1=sub(G[1],sc(G[2],B*inv(A)))
        res=psum([sc(mul(r0,r0),A),sc(mul(r0,r1),-B),sc(mul(r1,r1),C)])
        n=norm(res,E)
        assert n and gcd(res,E)==[1],(a,kappa)
        ns.append(n)
assert len(tail)==len(ns)==20
assert prod(tail)==239 and prod(ns)==170,(prod(tail),prod(ns))
print('mod283 all20 ordered pairs: stationary cubic leader20, tail leader product239')
print('20 stationary cubic quotient norms nonzero, product170; all gcds one')
