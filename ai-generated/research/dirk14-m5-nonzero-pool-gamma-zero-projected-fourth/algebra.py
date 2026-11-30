"""Reusable monic quotient arithmetic extracted from the pinned seven-head-late replay."""
from math import isqrt
DEN=840
def lin(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def integer_J(f,z):
    assert all(DEN%(i+1)==0 for i in range(len(f)))
    return lin([0]+[c*(DEN//(i+1)) for i,c in enumerate(f)],z)

def det_int(A):
    M=[r[:] for r in A]; n=len(M); sign=prev=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        piv=M[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num=piv*M[i][k]-M[i][j]*M[j][k]
                assert num%prev==0
                M[i][k]=num//prev
            M[i][j]=0
        prev=piv
    return sign*M[-1][-1]

def det_mod(A,p):
    M=[[x%p for x in r] for r in A]; n=len(M); v=1
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];v=-v
        piv=M[j][j]; v=v*piv%p; inv=pow(piv,-1,p)
        for i in range(j+1,n):
            t=M[i][j]*inv%p
            for k in range(j+1,n):M[i][k]=(M[i][k]-t*M[j][k])%p
    return v%p

def tr(A):return [list(row) for row in zip(*A)]
def crt_col(A,k,v):return [row[:k]+[a]+row[k+1:] for row,a in zip(A,v)]
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def coeff(f,i):return f[i] if i<len(f) else 0

def div_z(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,r

from math import prod

class Prime:
    def __init__(self,p):
        self.p=p;self.zero=0;self.one=1;self.dim=1
    def add(self,a,b):return (a+b)%self.p
    def mul(self,a,b):return a*b%self.p
    def neg(self,a):return -a%self.p
    def sub(self,a,b):return (a-b)%self.p
    def cn(self,a):return a%self.p
    def expand(self,a):return [a]
    def lift(self,v):return v[0]

class Monic:
    def __init__(self,B,f):
        assert f[-1]==B.one
        self.b=B;self.f=tuple(f);self.n=len(f)-1
        self.p=B.p;self.dim=B.dim*self.n;self.zero=(B.zero,)*self.n
        self.one=self.emb(B.one)
        assert self.n>=2
        self.x=(B.zero,B.one)+(B.zero,)*(self.n-2)
    def emb(self,a):return (a,)+(self.b.zero,)*(self.n-1)
    def cn(self,a):return self.emb(self.b.cn(a))
    def add(self,a,b):return tuple(map(self.b.add,a,b))
    def sub(self,a,b):return tuple(map(self.b.sub,a,b))
    def neg(self,a):return tuple(map(self.b.neg,a))
    def mul(self,a,b):
        B=self.b;n=self.n
        c=[B.zero]*(2*n-1)
        for i,x in enumerate(a):
            if x==B.zero:continue
            for j,y in enumerate(b):
                if y!=B.zero:c[i+j]=B.add(c[i+j],B.mul(x,y))
        for j in range(2*n-2,n-1,-1):
            if c[j]==B.zero:continue
            for i,z in enumerate(self.f[:-1]):
                if z!=B.zero:c[j-n+i]=B.sub(c[j-n+i],B.mul(c[j],z))
        return tuple(c[:n])
    def expand(self,a):return [v for c in a for v in self.b.expand(c)]
    def lift(self,v):
        m=self.b.dim
        return tuple(self.b.lift(v[j:j+m]) for j in range(0,self.dim,m))
    def matrix(self,a):
        cols=[]
        for i in range(self.dim):
            e=[int(i==j) for j in range(self.dim)]
            cols.append(self.expand(self.mul(a,self.lift(e))))
        return tr(cols)
    def norm(self,a):
        M=self.matrix(a);d=det_mod(M,self.p)
        assert d==det_int(M)%self.p
        return d
    def inv(self,a):
        p=self.p;n=self.dim
        M=[r+[int(i==0)] for i,r in enumerate(self.matrix(a))]
        for j in range(n):
            piv=next((i for i in range(j,n) if M[i][j]%p),None)
            assert piv is not None,"nonunit inverse"
            M[piv],M[j]=M[j],M[piv]
            u=pow(M[j][j],-1,p)
            M[j]=[x*u%p for x in M[j]]
            for k in range(n):
                if k==j:continue
                s=M[k][j]
                if s:M[k]=[(x-s*y)%p for x,y in zip(M[k],M[j])]
        v=self.lift([r[-1] for r in M])
        assert self.mul(a,v)==self.one
        return v

def rs(R,a):
    out=R.zero
    for c in a:out=R.add(out,c)
    return out
def power(R,a,k):
    out=R.one
    for _ in range(k):out=R.mul(out,a)
    return out
def ev(R,f,z):
    v=R.zero
    for a in reversed(f):v=R.add(R.mul(v,z),a)
    return v
def horner_quot(R,f,r):
    q=[f[-1]]
    for a in reversed(f[1:-1]):q.append(R.add(a,R.mul(r,q[-1])))
    q.reverse()
    return q,R.add(f[0],R.mul(r,q[0]))
def pt(R,a):
    a=list(a)
    while a and a[-1]==R.zero:a.pop()
    return a
def pa(R,a,b):
    return pt(R,(R.add(a[i] if i<len(a) else R.zero,b[i] if i<len(b) else R.zero)
                 for i in range(max(len(a),len(b)))))
def ps(R,a,k):return pt(R,(R.mul(q,k) for q in a))
def pm(R,a,b):
    if not a or not b:return []
    out=[R.zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=R.add(out[i+j],R.mul(x,y))
    return pt(R,out)
def polydet(R,M):
    n=len(M)
    if n==1:return M[0][0]
    S=[]
    for k in range(n):
        N=polydet(R,[row[:k]+row[k+1:] for row in M[1:]])
        S=pa(R,S,ps(R,pm(R,M[0][k],N),R.cn((-1)**k)))
    return S

