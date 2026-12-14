"""Exact arithmetic for the adjacent terminal double with singleton clock 1."""
from itertools import permutations
from math import factorial
import sympy as s
from sympy.polys.fields import field

X = s.Symbol("x")
D_n = s.Poly(5*X**2-6*X+2, X, domain=s.QQ)
mass2 = 5*X**2-5*X+1
mass3 = 30*X**3-56*X**2+36*X-9
QK,qx = field("x",s.QQ)

def params(K,x):
    d=5*x*x-6*x+2
    return (30*x*x-38*x+13)/(6*d), (30*x*x-41*x+15)/(30*d)

def liftfield(P):
    # A single irreducible defines all of its characteristic-zero embeddings.
    assert P.is_irreducible
    z=s.CRootOf(P.as_expr(),0)
    K=s.QQ.algebraic_field(z)
    return K,K.from_sympy(z)

def quadratic(K,S,T):
    cv=getattr(K,"convert",K)
    class E:
        def __init__(self,p=0,q=0): self.p,self.q=cv(p),cv(q)
        @staticmethod
        def c(p): return p if type(p) is E else E(p)
        def __add__(a,b):
            b=E.c(b); return E(a.p+b.p,a.q+b.q)
        __radd__=__add__
        def __neg__(a): return E(-a.p,-a.q)
        def __sub__(a,b): return a+-E.c(b)
        def __rsub__(a,b): return E.c(b)+-a
        def __mul__(a,b):
            b=E.c(b)
            return E(a.p*b.p-T*a.q*b.q,a.p*b.q+a.q*b.p+S*a.q*b.q)
        __rmul__=__mul__
        def __pow__(a,n): return prod((a for _ in range(n)))
        def norm(a): return a.p*a.p+S*a.p*a.q+T*a.q*a.q
        def inv(a):
            n=a.norm(); assert n
            return E((a.p+S*a.q)/n,-a.q/n)
        def __truediv__(a,b): return a*E.c(b).inv()
        def __rtruediv__(a,b): return E.c(b)*a.inv()
        def __bool__(a): return bool(a.p) or bool(a.q)
    def prod(fs):
        p=E(1)
        for f in fs:p*=f
        return p
    return E,prod

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c

def elementary(c):
    p=[c[0]*0+1]
    for z in c:p=mul(p,[-z,1])
    return p

def J(c,i):
    return sum(v/(j+1) for j,v in enumerate(elementary(c[:i]+c[i+1:])))

def pair_data(c,prod):
    pi=[prod(c[i]-z for j,z in enumerate(c) if j!=i) for i in range(5)]
    j=[J(c,i) for i in range(5)]
    m=[v/p for v,p in zip(j,pi)]
    L=[-sum(j[i]**2*prod((z-c[k])/(c[i]-c[k]) for k in range(4) if k!=i)
            for i in range(4)) for z in c]
    def terms(i,j):
        d=(c[i]-c[j])**2/(pi[i]*pi[j])
        return m[i]*m[j]+(L[i]+L[j])/(2*pi[i]*pi[j]),d,d*(c[i]+c[j])
    A,B,_=terms(0,1)
    U=(m[1]*c[1]-A)/B
    A,B,C=map(sum,zip(terms(0,2),terms(1,2)))
    p=C-B*c[1]
    h=m[2]*c[2]-A-B*U
    def scaled(i,j):
        A,B,C=terms(i,j)
        return A*p+B*(p*U-c[1]*h)+C*h
    return m,p,h,scaled

def prefix(c,E,m,p,W,zero2=False):
    R=[[E(0)]*5 for _ in c]
    for j in range(1,4):
        for i in range(j):
            R[j][i]=p*c[j] if zero2 and j==1 else W(i,j)/m[j]
    return R

def centered(c,E,m,p,R):
    x=c[4]
    return (sum(m[k]*R[k][j]*R[j][i]*(c[i]-x)*(c[j]-x)*(c[k]-x)
                for k in range(4) for j in range(k) for i in range(j))
            -p**2*(E(1)/2-x)**3/6)

def stage5(c,E,R):
    V=[]
    for i in range(4):
        v=[E(1)]+[E(0)]*i
        for j in range(i):
            for d,q in enumerate(V[j]):v[d+1]+=R[i][j]*q
        V.append([q/(c[4]-c[i]) for q in v])
    F=list(reversed(elementary(c)))  # complement removes one of the two x copies
    Q=[E(0)]*5
    for j in range(2,7):
        v=[(720//factorial(j))*F[6-j]]
        for k in range(2,j):v=mul(v,[k,1])
        for i,w in enumerate(v):Q[i]+=w
    assert not Q[0] and Q[1].norm()
    rhs=[v/Q[1] for v in mul(Q[1:],[1,1])[1:]]
    for j in range(3,-1,-1):
        R[4][j]=rhs[j]/V[j][j]
        for i,v in enumerate(V[j]):rhs[i]-=R[4][j]*v
    assert not any(rhs)

def dot(a,b):return sum(v*w for v,w in zip(a,b))

def endpoint(c,m,R):
    w=[dot(row,c)+z*z for row,z in zip(R,c)]
    ell=[m[i]*(1-c[i])-sum(m[j]*R[j][i] for j in range(i+1,5)) for i in range(5)]
    return dot(ell,w)

def num(a):return s.Poly(a.norm().numer.as_expr(),X,domain=s.QQ).monic()

def clocks(K,x):
    S,T=params(K,x)
    E,prod=quadratic(K,S,T)
    a=E(0,1); b=E(S,-1)
    rows=[[E(0),*r,E(x)] for r in [(E(1),a,b),(a,E(1),b),(a,b,E(1))]]
    return E,prod,rows

# Weight singularities (the same J numerators for every chronology).
E,prod,rows=clocks(QK,qx); c=rows[0]
assert J(c,1).p == -(30*qx**3-56*qx**2+36*qx-9)/(360*(5*qx*qx-6*qx+2))
assert J(c,4).p == -1/(360*(5*qx*qx-6*qx+2))
assert J(c,2).norm() == -(5*qx*qx-5*qx+1)/3600
assert J(c,2).q == (2*qx-1)/12
assert s.resultant(mass2,mass3,X)==305

# Fully saturated center-cube numerators and exact algebraic endpoint checks.
for i,degree in enumerate((18,22,16)):
    c=rows[i]
    m,p,h,W=pair_data(c,prod)
    assert s.gcd(num(p),num(h)) == D_n.monic()**(2 if i==0 else 1)
    F=num(centered(c,E,m,p,prefix(c,E,m,p,W)))
    unit=[Q for Q,e in F.factor_list()[1] if Q.monic()!=D_n.monic()]
    assert len(unit)==1 and unit[0].degree()==degree
    K,z=liftfield(unit[0])
    U,mul_U,rows_U=clocks(K,z); c=rows_U[i]
    m,p,h,W=pair_data(c,mul_U)
    assert p.norm() and all(w.norm() for w in m[1:4])
    A=prefix(c,U,m,p,W)
    A=[[u/p for u in row] for row in A]
    stage5(c,U,A)
    assert endpoint(c,m,A).norm()
    print("nonzero masses:",degree,"degree center factor, endpoint obstruction")

# A zero early singleton mass lies over one of these two irreducibles.
for P,goal in [(mass2,["cube","cube","pair","pair","pivot","pair"]),
               (mass3,["cube","pair","pair"])]:
    K,z=liftfield(s.Poly(P,X,domain=s.QQ))
    U,mul_U,rows_U=clocks(K,z)
    if P==mass2:
        A,B=U((z+2)/6),U(1-z)
        rows_U=[[U(0),*r,U(z)] for r in permutations([A,B,U(1)])]
    out=[]
    for c in rows_U:
        m,p,h,W=pair_data(c,mul_U)
        iz=[i for i in range(1,4) if not m[i]]
        assert len(iz)==1 and all(m[i].norm() for i in range(1,4) if i not in iz)
        j=iz[0]
        if not p:
            assert h.norm(); out.append("pivot")
        elif j!=1:
            assert p.norm() and any(W(i,j).norm() for i in range(j))
            out.append("pair")
        else:
            assert p.norm() and centered(c,U,m,p,prefix(c,U,m,p,W,True)).norm()
            out.append("cube")
    assert out==goal
    print("zero mass:",s.degree(P,X),",".join(out))
