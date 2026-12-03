"""Independent stdlib exact verifier: polynomial arithmetic, padded Sylvester grid, quotient rings."""
from fractions import Fraction as F
from constants import FACTORS,FIBRES,result

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,c in enumerate(a):
        z[i]+=c
    for i,c in enumerate(b):
        z[i]+=c
    return trim(z)

def scale(a,c):
    return trim([k*c for k in a]) if c else []

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    if not a or not b:
        return []
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            z[i+j]+=v*w
    return trim(z)

def numdiv(a,b):
    return F(a,b) if isinstance(a,int) and isinstance(b,int) else a/b

def divide(a,b):
    assert b
    a=trim(a)
    z=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b)
        c=numdiv(a[-1],b[-1])
        z[i]=c
        for j,v in enumerate(b):
            a[i+j]-=c*v
        a=trim(a)
    return trim(z),a

def exact(a,b):
    z,r=divide(a,b)
    assert not r
    return z

def monic(a):
    return scale(a,numdiv(1,a[-1])) if a else []

def gcd(a,b):
    while b:
        a,b=b,divide(a,b)[1]
    return monic(a)

def egcd(a,b):
    s,t=[1],[]
    while b:
        q,r=divide(a,b)
        a,b,s,t=b,r,t,sub(s,mul(q,t))
    fac=numdiv(1,a[-1])
    return scale(a,fac),scale(s,fac)

def evaluate(a,x):
    v=0
    for c in reversed(a):
        v=v*x+c
    return v

def I(a):
    return [0]+[numdiv(c,i+1) for i,c in enumerate(a)] if a else []

def get(a,i):
    return a[i] if 0<=i<len(a) else 0

class RatX:
    """Reduced fractions over Q[X] (for independent global degree checking)."""
    def __init__(self,n=0,d=(1,)):
        n=trim([F(v) for v in n] if isinstance(n,(list,tuple)) else [F(n)])
        d=trim([F(v) for v in d])
        assert d
        a=gcd(n,d)
        n,d=exact(n,a),exact(d,a)
        k=1/d[-1]
        self.n=scale(n,k)
        self.d=scale(d,k)
    def __bool__(self):
        return bool(self.n)
    def __neg__(self):
        return RatX(scale(self.n,-1),self.d)
    def __add__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(add(mul(self.n,b.d),mul(self.d,b.n)),mul(self.d,b.d))
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(mul(self.n,b.n),mul(self.d,b.d))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        assert b
        return RatX(mul(self.n,b.d),mul(self.d,b.n))
    def __rtruediv__(self,b):
        return RatX(b)/self
    def __pow__(self,n):
        assert n>=0
        a=RatX(1)
        for _ in range(n):
            a=a*self
        return a

class QMod:
    """An element of Q[x]/(f). Each division must replay a Bezout unit check."""
    def __init__(self,f,a=0):
        self.f=f
        self.a=divide(trim([F(v) for v in a] if isinstance(a,(tuple,list)) else [F(a)]),f)[1]
    def elt(self,b):
        if isinstance(b,QMod):
            assert b.f==self.f
            return b
        return QMod(self.f,b)
    def __bool__(self):
        return bool(self.a)
    def __neg__(self):
        return QMod(self.f,scale(self.a,-1))
    def __add__(self,b):
        b=self.elt(b)
        return QMod(self.f,add(self.a,b.a))
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=self.elt(b)
        return QMod(self.f,mul(self.a,b.a))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=self.elt(b)
        assert b
        a,c=egcd(b.a,self.f)
        assert a==[1] and divide(mul(b.a,c),self.f)[1]==[1]
        return QMod(self.f,mul(self.a,c))
    def __rtruediv__(self,b):
        return self.elt(b)/self
    def __pow__(self,n):
        assert n>=0
        a=self.elt(1)
        for _ in range(n):
            a=a*self
        return a

def build(x):
    """Construct the three omega coefficient lists over an independent univariate u model."""
    q=x*x-4*x+1
    d=5*x*x-14*x+5
    dm=(x-2)*(2*x-1)
    y=-x*(x+1)/q
    ly=[x*(x+1),q]
    p3=[0,x,-x-1,1]
    p4=mul([-y,1],p3)
    L3=I(p3)
    J4=I(p4)
    J4x=I([0]+p4)
    E=evaluate(L3,1)
    Y=evaluate(L3,y)
    phi0=-x*(x+1)/(5*dm)
    alpha0=phi0-y
    alpha=[alpha0,6*(1-x)**2/(5*dm)]
    mu=q/(10*dm)
    U=[0,1]
    p1=[-1,1]
    py=[-y,1]
    U1=mul(U,p1)
    Uy=mul(U,py)
    assert not(alpha0-3*x*(x+1)*(3*x*x-7*x+3)/(5*dm*q))
    psi=add(scale(mul(U1,py),alpha0/y),
            add(scale(Uy,evaluate(J4x,1)/(E*(1-y))),
                scale(U1,evaluate(J4x,y)/(Y*y*(y-1)))))
    denQ=10*dm*q
    denV=60*dm*q*q*d
    denH=240*(x-2)*q**3*d
    divV=mul([0,0,1],mul(p1,ly))
    Q=[scale([0,mu],denQ),
       scale(add(alpha,[y,mu-1]),denQ),
       scale(alpha,denQ)]
    V0=sub(sub(J4x,mul(L3,psi)),scale(mul([0,0,1],p4),mu))
    V1=mul(p4,sub(psi,mul(U,alpha)))
    V=[exact(scale(v,denV),divV) for v in (V0,V1)]
    # I[-XI p3 + X p4/4] is the omega,u-independent part of the primitive.
    prim=add(scale(I([0]+L3),-1),scale(J4x,F(1,4)))
    Lu=[sub(prim,scale(mul(U,J4),F(1,4))),mul(U,J4)]
    def Lz(z):
        j=evaluate(J4,z)
        return [[evaluate(prim,z),-j/4],[0,j]]
    L1,Ly=Lz(1),Lz(y)
    N=[scale(L3,-1),p4]
    H=[]
    for j in range(3):
        h0=scale(Lu[j],y-1) if j<2 else []
        hy=scale(mul(U1,add(mul(N[0],Ly[j]) if j<2 else [],
                            mul(N[1],Ly[j-1]) if j>0 else [])),1/(y*Y))
        h1=scale(mul(Uy,add(mul(N[0],L1[j]) if j<2 else [],
                            mul(N[1],L1[j-1]) if j>0 else [])),1/E)
        H.append(exact(scale(add(h0,sub(hy,h1)),denH),scale(divV,x-1)))
    return Q,V,H,ly,d,dm,q

def res21(A,V):
    return add(sub(mul(A[2],mul(V[0],V[0])),mul(A[1],mul(V[0],V[1]))),
               mul(A[0],mul(V[1],V[1])))

def ab(Q,V,H,x,d,dm,q):
    den=[0,dm*q*q]
    A=exact(res21(Q,V),den)
    B=exact(res21(H,V),scale(mul(den,[x,-1]),d))
    return A,B

def determinant(a):
    """Fraction-free Bareiss with exact rational divisions and row pivots."""
    a=[[F(v) for v in r] for r in a]
    n=len(a)
    prev,sgn=F(1),1
    for j in range(n-1):
        k=next((i for i in range(j,n) if a[i][j]),None)
        if k is None:
            return 0
        if k!=j:
            a[k],a[j]=a[j],a[k]
            sgn=-sgn
        p=a[j][j]
        for i in range(j+1,n):
            for l in range(j+1,n):
                a[i][l]=(a[i][l]*p-a[i][j]*a[j][l])/prev
            a[i][j]=0
        prev=p
    return sgn*a[-1][-1]

def padded_res55(A,B):
    a=list(reversed((A+[0]*6)[:6]))
    b=list(reversed((B+[0]*6)[:6]))
    return determinant([[0]*i+r+[0]*(4-i) for r in (a,b) for i in range(5)])

def main():
    x=RatX((0,1))
    Q,V,H,_,d,dm,q=build(x)
    A,B=ab(Q,V,H,x,d,dm,q)
    assert len(A)==len(B)==6
    assert all(k.d==[1] for p in (Q,V,H) for l in p for k in l if isinstance(k,RatX))
    def pol_as_coeffs(A):
        assert all(not isinstance(c,RatX) or c.d==[1] for c in A)
        return [c.n if isinstance(c,RatX) else [F(c)] for c in A]
    A,B=map(pol_as_coeffs,(A,B))
    assert [max(map(len,L))-1 for L in (A,B)]==[12,12]
    C=[F(1)]
    for p,m in FACTORS:
        for _ in range(m):
            C=mul(C,list(p))
    assert len(C)==119
    first=None
    # Degree bound 5*12+5*12 = 120; compare in characteristic zero at 121 exact values.
    for k in range(3,124):
        lhs=padded_res55([evaluate(a,k) for a in A],[evaluate(b,k) for b in B])
        rhs=evaluate(C,k)
        if first is None:
            assert lhs and rhs
            first=lhs/rhs
        assert lhs==first*rhs

    rows=[]; last=None
    for f,_ in FIBRES:
        f=list(map(F,f))
        a=QMod(f,[0,1])
        Q,V,H,ly,_,_,_=build(a)
        g=gcd(trim([evaluate(c,a) for c in A]),trim([evaluate(c,a) for c in B]))
        assert g
        sq=exact(g,gcd(g,trim([i*g[i] for i in range(1,len(g))])))
        guards=mul([0,-1,1],mul([-a,1],ly))
        h=exact(sq,gcd(sq,guards))
        rows.append(tuple(len(p)-1 for p in (g,sq,h)))
        if len(h)==1:
            continue
        assert len(f)==12 and len(h)==2
        U=-numdiv(h[0],h[1])
        fq,fv,fh=(trim([evaluate(p,U) for p in a]) for a in (Q,V,H))
        last=(len(fq)-1,len(fv)-1,len(fh)-1,len(gcd(fq,fh))-1)
    result(rows,last)

if __name__=='__main__':
    main()
