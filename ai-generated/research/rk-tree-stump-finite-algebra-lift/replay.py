from fractions import Fraction as Q
from itertools import product
from math import prod

def trees(p):
    T=[()]; order={():1}
    for n in range(2,p+1):
        def forests(left,start):
            if not left:
                yield (); return
            for i in range(start,len(T)):
                t=T[i]
                if order[t]>left: break
                for tail in forests(left-order[t],i):
                    yield (t,)+tail
        layer=list(forests(n-1,0))
        order.update((t,n) for t in layer); T.extend(layer)
    return T,order

def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def mv(A,v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]

def inv(A):
    n=len(A)
    a=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,n) if a[k][j])
        a[j],a[k]=a[k],a[j]
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                z=a[i][j]; a[i]=[x-z*y for x,y in zip(a[i],a[j])]
    return [row[n:] for row in a]

class Algebra:
    def __init__(self,d,monomial_product):
        self.d=d; self.mp=monomial_product
        self.one=[Q(1)]+[Q(0)]*(d-1)
        self.basis=[[Q(i==j) for i in range(d)] for j in range(d)]
    def mul(self,u,v):
        out=[Q(0)]*self.d
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                if x and y:
                    z=self.mp(i,j)
                    if z is not None:
                        k,a=z; out[k]+=a*x*y
        return out
    def power(self,u,k):
        v=self.one
        for _ in range(k): v=self.mul(v,u)
        return v

def split_product(i,j):
    if i&j: return None
    return i|j,1

def nonsplit_product(i,j):
    # basis 1, theta, eps, theta*eps, delta, theta*delta
    a,b=i//2,j//2
    if a and b: return None
    k=(i%2)+(j%2)
    return 2*(a+b)+(k%2),2 if k==2 else 1

def simplex(B,q):
    k=B.d-1
    exponents=[a for a in product(range(q+1),repeat=k) if sum(a)<=q]
    X=[list(map(Q,a)) for a in exponents]
    V=[[prod(x**j for x,j in zip(row,a)) for a in exponents] for row in X]
    ev=[]
    for a in exponents:
        v=B.one
        for u,j in zip(B.basis[1:],a):
            v=B.mul(v,B.power(u,j))
        ev.append(v)
    E=mm(list(map(list,zip(*ev))),inv(V))
    return X,E

def coeff_matrix(n):
    return inv([[Q(i)**j for j in range(n)] for i in range(n)])

def split_curves(B,q):
    directions=[(1,0,0),(0,1,0),(0,0,1),(1,1,0)]
    n=q+1; V=coeff_matrix(n)
    X=[[Q(i*w) for w in line] for line in directions for i in range(n)]
    E=[[Q(0)]*(len(directions)*n) for _ in range(4)]
    E[0][:n]=V[0]
    if q>=1:
        E[1][:n]=V[1]; E[2][n:2*n]=V[1]; E[3][2*n:3*n]=V[1]
    if q>=2:
        for j in range(n):
            E[3][j]-=V[2][j]; E[3][n+j]-=V[2][j]; E[3][3*n+j]+=V[2][j]
    return X,E

def theta_jet(coeff):
    # in Q[theta]/(theta^2-2), extract value and first derivative at theta
    value=[Q(0),Q(0)]; deriv=value.copy()
    for j,c in enumerate(coeff):
        value[j%2]+=c*2**(j//2)
        if j: deriv[(j-1)%2]+=j*c*2**((j-1)//2)
    return value,deriv

def nonsplit_curves(B,q):
    # z -> theta(z) has zero derivative at theta, while eps(z), theta*eps(z)
    # have derivatives 1 and theta. Use a second curve for delta.
    n=3*q+1; V=coeff_matrix(n)
    X=[]
    for line in (0,1):
        for i in range(n):
            z=Q(i); e=(z*z-2)*z/4; te=(z*z-2)/2
            X.append([z-e,e,te,0,0] if line==0 else [z-e,0,0,e,te])
    E=[[Q(0)]*(2*n) for _ in range(6)]
    for j,c in enumerate(zip(*V)):
        val,der=theta_jet(c)
        E[0][j],E[1][j]=val
        E[2][j],E[3][j]=der
        E[4][n+j],E[5][n+j]=der
    return X,E

def certify_sampling(B,X,E,q):
    # Independent exact verification on a basis of all total-degree <= q polynomials.
    count=0
    for a in product(range(q+1),repeat=B.d-1):
        if sum(a)>q: continue
        v=B.one
        for u,j in zip(B.basis[1:],a):
            v=B.mul(v,B.power(u,j))
        vals=[prod(x**j for x,j in zip(row,a)) for row in X]
        assert mv(E,vals)==v,(q,a)
        count+=1
    return count

def check(B,sampler,p):
    T,order=trees(p)
    # Arbitrary signed linear extension and output, not tailored to the test trees.
    D=[[Q(((i+2)*(j+3)+i*j*j)%11-5,3) for j in range(B.d)] for i in range(B.d)]
    lam=[Q((-1)**i*(i+1),2) for i in range(B.d)]
    layers=[sampler(B,q) for q in range(p)]
    checks=sum(certify_sampling(B,X,E,q) for q,(X,E) in enumerate(layers))
    X,E=layers[-1]; X0=[[Q(1)]+row for row in X]
    A=mm(mm(X0,D),E); b=mm([lam],E)[0]
    assert len(A)==len(X)
    direct={}
    for t in T:
        v=B.one
        for u in t: v=B.mul(v,mv(D,direct[u]))
        direct[t]=v
    def compare(A,b):
        out={}
        for t in T:
            factors=[mv(A,out[u]) for u in t]
            out[t]=[prod(f[i] for f in factors) for i in range(len(A))]
            assert sum(x*y for x,y in zip(b,out[t]))==sum(x*y for x,y in zip(lam,direct[t])),t
    compare(A,b)
    sizes=[len(X) for X,E in layers]
    s=sum(sizes); A1=[[Q(0)]*s for _ in range(s)]; start=0
    for q,(X,E) in enumerate(layers):
        if q:
            old=start-sizes[q-1]
            chunk=mm(mm([[Q(1)]+row for row in X],D),layers[q-1][1])
            for i,row in enumerate(chunk):
                A1[start+i][old:start]=row
        start+=sizes[q]
    b1=[Q(0)]*(s-sizes[-1])+b
    assert all(not A1[i][j] for i in range(s) for j in range(i,s))
    compare(A1,b1)
    return len(A),s,checks,2*len(T)

total=0
for name,B,sampler,ps in (
    ("split grid",Algebra(4,split_product),simplex,range(2,6)),
    ("split curves",Algebra(4,split_product),split_curves,range(2,8)),
    ("nonsplit curves",Algebra(6,nonsplit_product),nonsplit_curves,range(2,6)),
    ("nonsplit grid",Algebra(6,nonsplit_product),simplex,range(2,5)),
):
    for p in ps:
        n,s,cols,asserts=check(B,sampler,p)
        total+=asserts
        print(f"{name}, p={p}: {n} RK / {s} ERK stages; {cols} interpolation checks; {asserts} tree checks.")
print(f"Total: {total} tree checks.")
