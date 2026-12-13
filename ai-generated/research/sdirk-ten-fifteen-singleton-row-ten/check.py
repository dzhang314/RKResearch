"""Exact two-prime replay for the six-stage clean-prefix obstruction.
Uses Python 3.8+ standard library only. Run without optimization.
"""
from itertools import permutations
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions are required")
# short polynomial operations, over integers mod p or the u quotient
def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def add(a,b):
    n=max(len(a),len(b));return trim([(a+[0]*n)[i]+(b+[0]*n)[i] for i in range(n)])
def sm(t,a): return trim([x*t for x in a])
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim(c)
def sub(a,b):return add(a,sm(-1,b))
def ev(a,x):
    z=0
    for v in reversed(a): z=z*x+v
    return z
def comp(a,b):
    z=[0]
    for v in reversed(a):z=add(mul(z,b),[v])
    return z
def mulv(parts):
    z=[1]
    for v in parts:z=mul(z,v)
    return z
def divr(a,b):
    q=[0]*max(1,len(a)-len(b)+1);a=trim(a)
    while len(a)>=len(b) and a!=[0]:
        n=len(a)-len(b);c=a[-1]/A(b[-1]);q[n]=c
        a=sub(a,[0]*n+sm(c,b))
    return trim(q),a
def exq(a,b,label):
    q,r=divr(a,b)
    if r!=[0]:raise ValueError((label,'nonzero remainder',r))
    return q
def solve(M,y):
    n=len(y);M=[list(r)+[u] for r,u in zip(M,y)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]!=0)
        M[i],M[j]=M[j],M[i]
        M[i]=[c/A(M[i][i]) for c in M[i]]
        for j in range(n):
            if i!=j:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [row[-1] for row in M]
def det(M):
    n=len(M)
    ans=0
    for pi in permutations(range(n)):
        v=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
        for i in range(n):v*=M[i][pi[i]]
        ans+=v
    return ans

class A:
    p=0;T=[]
    def __init__(self,a=0):
        if isinstance(a,A): self.a=a.a[:];return
        a=a if isinstance(a,list) else [a]
        assert all(isinstance(c,int) for c in a)
        self.a=trim([x%self.p for x in a])
        while len(self.a)>len(self.T):
            i=len(self.a)-len(self.T)-1
            c=self.a[-1];self.a.pop()
            for j,b in enumerate(self.T):self.a[i+j]=(self.a[i+j]-c*b)%self.p
            self.a=trim(self.a)
    def __repr__(self):return str(self.a)
    def __eq__(self,b):return self.a==A(b).a
    def __add__(self,b):return A(add(self.a,A(b).a))
    __radd__=__add__
    def __neg__(self): return A(sm(-1,self.a))
    def __sub__(self,b): return self+-A(b)
    def __rsub__(self,b): return A(b)+-self
    def __mul__(self,b):return A(mul(self.a,A(b).a))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        r=A(1)
        for i in range(n):r*=self
        return r
    def inv(self):
        n=len(self.T);p=self.p
        M=list(map(list, zip(*[((self*A([0]*j+[1])).a+[0]*n)[:n] for j in range(n)])))
        for i in range(n):M[i].append(int(i==0))
        for i in range(n):
            j=next((j for j in range(i,n) if M[j][i]%p),None)
            if j is None:raise ZeroDivisionError((self,self.T))
            M[i],M[j]=M[j],M[i]
            a=pow(M[i][i],-1,p)
            M[i]=[a*c%p for c in M[i]]
            for j in range(n):
                if i!=j:M[j]=[(c-M[j][i]*d)%p for c,d in zip(M[j],M[i])]
        return A([r[-1] for r in M])
    def __truediv__(self,b):return self*A(b).inv()
    def __rtruediv__(self,b):return A(b)*self.inv()

def audit(p,a,L5):
    A.p=p;A.T=[0]
    inv=lambda d:pow(d,-1,p)
    r = [0]*5
    for i in range(4,-1,-1):
        r[i]=(L5[i+1]+(a*r[i+1] if i<4 else 0))%p
    assert (L5[0]+a*r[0])%p==0
    gam0=sum(z*inv(i+1) for i,z in enumerate(r))*inv(2*ev(r,a))%p
    t=A((1-a)*inv(gam0))
    PP=mul([-t+1,1],add([1,2,1],[-4*t/5+t*t/10,-4*t/5]))
    p0,p1,p2,p3=PP
    assert p3==1
    (p0*(p0+p2+2)).inv()
    K=[p1-2*p0,p2+p0,A(1)]
    T=[4*p1-2*p2-6*p0,-8*p1+5*p2-6+15*p0,3*p1-4*p2+7-10*p0,2*(p2+2+p0)]
    A.T=[z.a[0]*inv(T[-1].a[0])%p for z in T[:-1]]
    u=A([0,1]);kap=1+2*u-u*u;H=-2+u+4*u*u-u**3
    ((u-1)*(u-2)).inv()
    z3=1+4*u-4*u*u+4*u*u*(3*u-2)/H
    ell=[p0,ev(K,u)/kap]
    ell[1].inv()
    ev(PP,-ell[0]/ell[1]).inv()
    xs=[A(0),u,2*u]
    zs=[A(1),kap,z3]
    for xi,zi in zip(xs,zs):assert ev(PP,xi)==ev(ell,xi)*zi
    alpha2=(z3-2*kap+1)/(2*u*u)
    alpha1=(kap-1)/u-alpha2*u
    # N on the basis 1,x,x²,z: A0(x)+z A1(x).
    C0=[[0,1],[-A(1)/2,-A(1),A(1)/2],[A(1)/3,0,-1,A(1)/3],[0]]
    C1=[[0],[A(1)/2],[-A(1)/3,(1+1/kap)/3],[0,1/kap]]
    def op(q):return [sum_poly(sm(c,g) for c,g in zip(q,V)) for V in [C0,C1]]
    def sum_poly(src):
        r=[0]
        for a0 in src:r=add(r,a0)
        return r
    V0,V1=op([-1,-alpha1,-alpha2,1])
    W=add(mul(V0,ell),mul(V1,PP))
    fac3=mulv([[-xi,1] for xi in xs])
    tail=exq(W,fac3,'W')
    assert len(tail)==2
    x4=-tail[0]/tail[1]
    ev(fac3,x4).inv()
    z4=ev(PP,x4)/ev(ell,x4)
    z4.inv()
    xs.append(x4);zs.append(z4)
    # J evaluated as the scaled primitive, J(X)=int_{-1}^X
    J=[A(0)]+[A(c)/(i+1) for i,c in enumerate(PP)]
    J[0]=-ev(J,-1)
    M=[[1,x,x*x,z] for x,z in zip(xs,zs)]
    I=solve(M,[x*z for x,z in zip(xs,zs)])
    N0,N1=op(I)
    svec=[x*z+ev(N0,x)+z*ev(N1,x) for x,z in zip(xs,zs)]
    Q=solve(M,[f/z for f,z in zip(svec,zs)])
    R=solve(M,[ev(J,x)/z for x,z in zip(xs,zs)])
    # Xi = xz+N(I)-z*Q; theta = J(phi)-z*R
    xi=add(mul(N0,mul(ell,ell)),sub(mul(PP,mul(ell,add([0,1],sub(N1,Q[:3])))),sm(Q[3],mul(PP,PP))))
    theta=sub(mul(J,mul(ell,ell)),add(mul(PP,mul(ell,R[:3])),sm(R[3],mul(PP,PP))))
    fac4=mul(fac3,[-x4,1])
    v=exq(xi,fac4,'Xi')
    w=exq(theta,fac4,'theta')
    assert len(v)==len(w)==3
    v[-1].inv()
    w[-1].inv()
    m,n=2,2
    syl=[[0]*i+v+[0]*(n-1-i) for i in range(n)]+[[0]*i+w+[0]*(m-1-i) for i in range(m)]
    d=det(syl)
    A(d).inv()
    print('a, gamma:',a,gam0,'monic gap cubic (low coefficients):',A.T,'Sylvester:',d.a)


def check_gates():
    # The two finite expansions are linear in the four coefficients of P,
    # and have degree at most eight in u. Check a basis over Q.
    for p,d1,d2,d3 in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
        P=lambda x:p+d1*x+d2*x*x+d3*x**3
        k=lambda x:1+2*x-x*x
        for u in map(F,range(9)):
            K=d1-2*p+(d2+p)*u+d3*u*u
            H=-2+u+4*u*u-u**3
            T=4*d1-2*d2-6*p+(-8*d1+5*d2-6*d3+15*p)*u+(3*d1-4*d2+7*d3-10*p)*u*u+2*(d2+2*d3+p)*u**3
            w=2-u
            assert P(w)-k(u)*p-w*K==w*(w-u)*(d2+p+2*d3)
            assert H*k(u)*P(2*u)-(k(2*u)*H+4*u*u*(3*u-2))*(p*k(u)+2*u*K)==2*u*u*k(u)*T


if __name__=='__main__':
    check_gates()
    print('Exact rational star and arithmetic identities passed')
    for p in [269,1997]:
        assert p>10 and all(p%i for i in range(2,p))
        inv=lambda d:pow(d,-1,p)
        L5=[-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1]
        roots=[a for a in range(p) if ev(L5,a)%p==0]
        assert len(roots)==5
        assert not any((t-s)%p for t,s in zip(mulv([[-a,1] for a in roots]),L5))
        print('Prime',p,'Gauss roots',roots)
        for a in roots:
            audit(p,a,L5)
