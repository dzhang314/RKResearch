"""Exact fixed-place polynomial engine: sparse FLINT vs independent Gaussian/probe interpolation."""
from math import isqrt,prod

D6=(1,-27,225,-825,1485,-1287,429)
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)
def mul(a,b):
    if not a or not b:return ()
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%p
    return trim(r)
def add(a,b):
    return trim(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p
                for i in range(max(len(a),len(b))))
def sc(a,s):return trim(v*s%p for v in a)
def at(a,x):
    v=0
    for q in reversed(a):v=(v*x+q)%p
    return v
def inv(a):
    assert int(a)%p
    return pow(int(a)%p,-1,p)
def div(a,b):return a*inv(b)%p
def prodpoly(a):
    r=(1,)
    for q in a:r=mul(r,q)
    return r
def set_prime(value,mode):
    global p,direct,C,XX,YY
    p=value
    direct=mode
    assert p>13 and 429%p and all(p%v for v in range(2,isqrt(p)+1))
    roots=tuple(v for v in range(p) if not at(D6,v))
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert sc(prodpoly(tuple((-v,1) for v in roots)),429)==tuple(v%p for v in D6)
    if not direct:
        from flint import fmpz_mod_mpoly_ctx
        C=fmpz_mod_mpoly_ctx.get(('x','y'),p,ordering='lex')
        XX,YY=C.gens()
    return roots

class H:
    def __init__(self,cs):
        self.a=trim(cs)
    @staticmethod
    def v(x):return x if isinstance(x,H) else H((int(x)%p,))
    def __add__(self,b):return H(add(self.a,H.v(b).a))
    __radd__=__add__
    def __neg__(self):return H(sc(self.a,-1))
    def __sub__(self,b):return self+-H.v(b)
    def __rsub__(self,a):return H.v(a)+-self
    def __mul__(self,b):return H(mul(self.a,H.v(b).a))
    __rmul__=__mul__
    def __pow__(self,n):
        v=H((1,))
        for _ in range(n):v=v*self
        return v

def row(ns,rhs):
    if not direct:
        return tuple(sum(div(c,t*prod(t-w for w in ns if w!=t))*v
                         for c,v in zip(prodpoly(tuple((-w,1) for w in ns if w!=t)),rhs))
                    for t in ns)
    A=[[pow(t,k,p) for t in ns] for k in range(1,len(ns)+1)]
    B=list(rhs)
    for j in range(len(ns)):
        k=next(k for k in range(j,len(ns)) if A[k][j])
        A[k],A[j],B[k],B[j]=A[j],A[k],B[j],B[k]
        u=inv(A[j][j])
        A[j]=[u*v%p for v in A[j]]
        B[j]=u*B[j]
        for k in range(len(ns)):
            if k==j:continue
            q=A[k][j]
            A[k]=[(x-q*y)%p for x,y in zip(A[k],A[j])]
            B[k]=B[k]-q*B[j]
    assert A==[[int(i==j) for j in range(len(ns))] for i in range(len(ns))]
    return tuple(B)
def ip(ns,vs,t):
    return sum(q*prod(div(t-w,u-w) for w in ns if w!=u) for u,q in zip(ns,vs))
def opening(a,b,c,r,X,Y):
    e=div(a**3,6)
    u=(div(b**3,6)-X)*inv(a*(b-a))
    db=div(b,2)-div(a,b)*u
    def l(t):
        return X*div(3*a,2)+(X*(b-div(a,2))+div(b**3*(b-2*a),12))*div(t-a,b-a)
    def h(t):
        return X*div(a,2)+(X*(db-div(a,2))+e*u)*div(t-a,b-a)
    ts=(a,b,c)
    ds=(e,X,Y)
    T=row(ts,(X*div(c*c,2),X*(div(c**3,3)+Y),X*div(c**4,4)+Y*l(c)))
    P=sum(d*s for d,s in zip(ds,T))-Y*h(c)
    lvals=(X*Y*div(9*a*a,5),Y*(u*a**4+db*b**4-div(b**5,5)),
           sum(t**4*v for t,v in zip(ts,T))-X*div(c**5,5))
    kvals=(X*Y*div(a*a,2),Y*(u*e*a+X*db*b),sum(t*d*v for t,d,v in zip(ts,ds,T)))
    l5=ip(ts,lvals,r)
    k1=ip(ts,kvals,r)
    ns=ts+(r,)
    q=row(ns,tuple(div(r**(k+1),k+1) for k in range(1,5)))
    v=row(ns,(0,X*Y,Y*l(r),l5))
    U=sum(t*q0 for t,q0 in zip(ds,q))
    V=sum((t-r)*d*q0 for t,d,q0 in zip(ts,ds,q))
    p2=v[-1]
    p1=sum(d*v0 for d,v0 in zip(ds,v))+X*Y*q[-1]-Y*h(r)
    l1=sum((t-r)*d*v0 for t,d,v0 in zip(ts,ds,v))+r*Y*h(r)-k1
    return P,p2,p1,U,V,l1
def determinant(M):
    n=len(M)
    v=[1]+[0]*((1<<n)-1)
    for mask in range(1,1<<n):
        r=mask.bit_count()-1
        bits=[i for i in range(n) if mask>>i&1]
        v[mask]=sum((-1)**(r-pos)*M[r][i]*v[mask^(1<<i)]
                    for pos,i in enumerate(bits))%p
    return v[-1]
def syl(f,g,m,n):
    assert len(f)<=m+1 and len(g)<=n+1
    F=tuple(reversed(f+(0,)*(m+1-len(f))))
    G=tuple(reversed(g+(0,)*(n+1-len(g))))
    A=[(0,)*k+F+(0,)*(n-1-k) for k in range(n)]
    A.extend((0,)*k+G+(0,)*(m-1-k) for k in range(m))
    return determinant(A)
def rem(f,g):
    while f and len(f)>=len(g):
        f=add(f,(0,)*(len(f)-len(g))+sc(g,-div(f[-1],g[-1])))
    return f
def resultant(f,g):
    if len(g)==1:return pow(g[0],len(f)-1,p)
    r=rem(f,g)
    if not r:return 0
    m,n=len(f)-1,len(g)-1
    return (((-1)**(m*n))*pow(g[-1],m-(len(r)-1),p)*resultant(g,r))%p
def interp_weights(m):
    ns=range(m+1)
    return tuple(sc(prodpoly(tuple((-t,1) for t in ns if t!=s)),inv(prod(s-t for t in ns if t!=s))) for s in ns)

def two_resultants(f, degrees_y, caps_x, drop, derivative):
    """Return three exact fixed-place guards and unsigned-field resultant sign convention.
    derivative=(i,j) for a required nonzero coefficient [X^i Y^j]P.
    f(X,Y) yields P and two measured polynomials to eliminate with P.
    """
    if not direct:
        P,*gs=f(XX,YY)
        assert P.degrees()[1]==2
        key=int(P.to_dict().get(derivative,0))
        z=[]
        for Q,n,d in zip(gs,degrees_y,caps_x):
            assert Q.degrees()[1]==n
            R=P.resultant(Q,1)
            assert int(R.degrees()[0])==d
            coeff=R.to_dict()
            assert all(j==0 and i>=drop for i,j in coeff)
            z.append(tuple(int(coeff.get((i,0),0)) for i in range(drop,d+1)))
        G=tuple(C.from_dict({(j,0):v for j,v in enumerate(zs) if v}) for zs in z)
        rs=int(G[0].resultant(G[1],0).to_dict().get((0,0),0))
    else:
        samples=[]
        pc=[]
        for i in range(max(caps_x)+1):
            P,*gs=f(H((i,)),H((0,1)))
            pc.append(P.a[derivative[1]] if len(P.a)>derivative[1] else 0)
            samples.append(tuple(syl(P.a,q.a,2,n) for q,n in zip(gs,degrees_y)))
        if derivative[0]==0:
            key=pc[0]
        else:
            c=()
            for v,w in zip(pc[:3],interp_weights(2)):c=add(c,sc(w,v))
            key=c[derivative[0]] if len(c)>derivative[0] else 0
        z=[]
        for i,d in enumerate(caps_x):
            R=()
            for v,b in zip(samples[:d+1],interp_weights(d)):R=add(R,sc(b,v[i]))
            assert len(R)==d+1 and all(not t for t in R[:drop])
            for j in range(d+1,len(samples)):assert at(R,j)==samples[j][i]
            z.append(R[drop:])
        rs=resultant(*z)
    assert key%p and rs%p
    return key%p,z[0][-1]%p,z[1][-1]%p,rs%p
