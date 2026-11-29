"""Standalone exact affine sixth-entrance replay; no CAS or third-party modules."""
from fractions import Fraction
from functools import lru_cache
from math import factorial

D = [1,-27,225,-825,1485,-1287,429]
J, K, M, H = [1,1],[5,3],[5,4],[5,2]
SPLITS = {1237:[184,435,507,731,803,1054],1361:[228,425,610,752,937,1134]}
DORMANT = [1071875,183750,-617750,-212200,68475,29578]

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def mul(a,b):
    if not a or not b:
        return []
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return trim(out)

def product(*f):
    out = [1]
    for a in f:
        out = mul(out, a if isinstance(a,(list,tuple)) else [a])
    return out

def horner(f,x,p=None):
    y = 0
    for a in f[::-1]:
        y = y*x+a
        if p:
            y %= p
    return y

def sylvester(a,b,z):
    m,n = len(a)-1,len(b)-1
    return ([[z]*i+a[::-1]+[z]*(n-i-1) for i in range(n)] +
            [[z]*i+b[::-1]+[z]*(m-i-1) for i in range(m)])

def val_lower(poly, r):
    if not poly:
        return 300
    f = list(poly)
    v = 0
    # Generic p_i can only increase each entry valuation.
    while not horner(f,r):
        v += 1
        f = [i*a for i,a in enumerate(f) if i]
    return v

def determinant(A,p):
    A = [row[:] for row in A]
    n = len(A)
    out = 1
    for i in range(n):
        j = next((j for j in range(i,n) if A[j][i] % p),None)
        if j is None:
            return 0
        if i != j:
            A[i],A[j] = A[j],A[i]
            out = -out
        z = A[i][i] % p
        out = out*z % p
        inv = pow(z,-1,p)
        for j in range(i+1,n):
            s = A[j][i]*inv % p
            for u in range(i+1,n):
                A[j][u] = (A[j][u]-s*A[i][u]) % p
    return out % p

def interp(v,p):
    basis,out = [1],[0]*len(v)
    for i in range(len(v)):
        f = v[0]*pow(factorial(i),-1,p) % p
        for j,b in enumerate(basis):
            out[j] = (out[j]+f*b) % p
        v = [(v[j+1]-v[j]) % p for j in range(len(v)-1)]
        basis = [b % p for b in mul(basis,[-i,1])]
    return trim(out)

def quo_rem(f,g,p):
    z = pow(g[-1],-1,p)
    q = [0]*max(0,len(f)-len(g)+1)
    f = f[:]
    while len(f)>=len(g):
        i = len(f)-len(g)
        a = f[-1]*z % p
        q[i] = a
        for j,x in enumerate(g):
            f[i+j] = (f[i+j]-a*x) % p
        f = trim(f)
    return trim(q),f

def gcd(f,g,p):
    while g:
        f,g = g,quo_rem(f,g,p)[1]
    return [a*pow(f[-1],-1,p) % p for a in f]

def add(a,b):
    r = [0]*max(len(a),len(b))
    for i,x in enumerate(a):
        r[i] += x
    for i,x in enumerate(b):
        r[i] += x
    return trim(r)

def forms(pc):
    p0,p1,p2,p3,p4 = pc[:5]
    return [
       [product(360), product(240,J,p4), product(36,J,M,p3),
        product(6,J,K,M,p2), product(H,J,K,M,p1)],
       [product(576), product(360,J,p4), product(48,J,M,p3),
        product(6,J,K,M,p2), [], product(-1,[5,1],H,J,K,M,p0)],
       [product(864,[-35,1],[-100,45,109]), product(1800,p4,[-35,1],[-25,5,26],J),
        product(120,p3,[-35,1],[-25,-5,32],J,M), [], [],
        product(5,p0,H,K,[4375,2375,-2025,-3515,158],J,M)],
    ]

def structural():
    forms0 = forms([1]*5)  # each nonzero coefficient has only a single fixed p_i, or none
    for row,offset in zip(forms0,(0,0,3)):
        assert all(len(co)-1 <= i+offset for i,co in enumerate(row))
    pivots = (-1,Fraction(-5,3),Fraction(-5,4),Fraction(-5,2))
    orders = []
    for q in (1,2):
        ss = []
        for r in pivots:
            vs = [[val_lower(c,r) for c in row] for row in forms0]
            A = sylvester(vs[0],vs[q],300)
            n = len(A)
            @lru_cache(None)
            def minimum(mask):
                i=mask.bit_count()
                if i==n:
                    return 0
                return min(A[i][j]+minimum(mask | 1<<j) for j in range(n) if not mask & (1<<j))
            ss.append(minimum(0))
        orders.append(tuple(ss))
    assert orders == [(4,2,3,1),(4,2,3,1)]
    print("characteristic-zero determinant valuation lower bounds", orders)

class RF:
    """Small exact rational functions in L, used for the independent formula audit."""
    def __init__(self,n,d=(1,)):
        self.n = list(n) if isinstance(n,(list,tuple)) else [n]
        self.d = list(d)
    @staticmethod
    def get(x):
        return x if isinstance(x,RF) else RF(x)
    def __add__(self,y):
        y=RF.get(y)
        return RF(add(mul(self.n,y.d),mul(y.n,self.d)),mul(self.d,y.d))
    __radd__=__add__
    def __neg__(self):
        return RF([-x for x in self.n],self.d)
    def __sub__(self,y):
        return self+(-RF.get(y))
    def __rsub__(self,y):
        return RF.get(y)+(-self)
    def __mul__(self,y):
        y=RF.get(y)
        return RF(mul(self.n,y.n),mul(self.d,y.d))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=RF.get(y)
        assert trim(y.n)
        return RF(mul(self.n,y.d),mul(self.d,y.n))
    def __rtruediv__(self,y):
        return RF.get(y)/self
    def __pow__(self,r):
        o=RF(1)
        for _ in range(r):
            o=o*self
        return o
    def __eq__(self,y):
        y=RF.get(y)
        return mul(self.n,y.d)==mul(y.n,self.d)

def symbolic_audit():
    L=RF([0,1]); j=L+1; k0=3*L+5; m0=4*L+5; h=2*L+5
    U=12*L/(5*j)
    V=36*L**2/(5*j*m0)
    Z=24*L**3/(5*j*k0*m0)
    ell=(L+5)/6; k=-L/30; m=-L/15
    C3=[-Z,V,-U,RF(1)]
    C4=mul(C3,[RF(-1),RF(1)])
    def prim(power):
        return [RF(0)]*(power+1)+[w/(i+power+1) for i,w in enumerate(C3)]
    U1,U2,U3=map(prim,(1,2,3))
    t2=[-2*L**2/(35*(L-5)), L*(L+5)/(7*(L-5)), -5*(L+5)/(7*(L-5))]
    dd=2*L/(7*(L-5)); ee=-L**2/(35*(L-5))
    assert U2 == add(mul([m,ell],U1),mul([RF(0),RF(0),k],C4))
    assert U3 == add(mul(t2,U1),mul([RF(0),RF(0),ee,dd],C4))
    A1=[m-1,ell]; A2=add(t2,[-m,-ell])
    br=add(mul([k],A2),mul([-RF(1)],mul(A1,[ee-k,dd])))
    C= -L/(210*(L-5))
    assert br == mul([C],mul([RF(-1),RF(1)],[L-35,5*(L+5)]))
    rootA = 2*(L+15)/(5*(L+5))
    assert horner(A2,rootA)==-(3*L-5)**2/(35*(L-5)*(L+5))
    newx=(35-L)/(5*(L+5))
    assert horner(add(U2,mul([RF(-1)],U1)),newx)/newx == (
        -(L-35)*(L-5)*(3*L-5)*RF(DORMANT)/(93750*j*(L+5)**5*k0*m0))
    assert horner(C3,RF(1)) == -(L-5)*(L+5)/(j*k0*m0)
    assert U**2*V**2-4*V**3-4*U**3*Z-27*Z**2+18*U*V*Z == (
        5184*L**6*(L+5)**2/(125*j**4*k0**2*m0**3))
    rr=[(4-U)/20,(2*V-3*U)/15,(2*V-3*Z)/10,-Z/5]
    qq=[RF(Fraction(1,5)),-U/4,V/3,-Z/2]
    delta=rr[0]*qq[1]-rr[1]*qq[0]
    assert delta == -3*L*h/(125*j**2*m0)
    # The three expressions are affine-linear in the five fixed coefficients.
    # The zero choice and the five unit vectors check every coefficient exactly.
    for i in range(-1,5):
        pc=[int(i==k_) for k_ in range(5)]
        p0,p1,p2,p3,p4=pc
        E,F,G=[[RF(x) for x in y] for y in forms(pc)]
        d= p0*L**5/Z
        for n in range(6):
            R4,R3,R2,R1 = {
                0:(U+1,-(V+U),Z+V,-Z),
                1:(p4*L,0,0,0),
                2:(0,p3*L**2,0,0),
                3:(0,0,p2*L**3,0),
                4:(0,0,0,p1*L**4),
                5:(-d,d*(U+1),-d*(V+U),d*(Z+V)),
            }[n]
            en=R4*qq[1]-R3*qq[0]; fn=rr[0]*R3-rr[1]*R4
            Y2=R2-(rr[2]*en+qq[2]*fn)/delta
            Y1=R1-(rr[3]*en+qq[3]*fn)/delta
            get=lambda row: row[n] if n < len(row) else RF(0)
            assert Y2 == L**3*get(F)/(6*j*k0*m0)
            assert Y1+(6*L/h)*Y2 == L**4*get(E)/(h*j*k0*m0)
            Aa=(5-3*L)/30
            Gn= delta*Aa*( (newx if n==0 else 0)+(d if n==5 else 0) )
            Gn -= en*Aa*newx/5+k*newx*(en*newx+fn)
            assert Gn == L**2*get(G)/(450000*j**2*(L+5)**2*m0)
    print("exact symbolic cubic, discriminant, next-debut, four primitive and cleared-row identities: OK")

def checks(p):
    roots = [a for a in range(p) if horner(D,a,p)==0]
    assert roots==SPLITS[p] and p>33 and 429%p!=0
    pivot = [a%p for a in product(J,J,J,J,K,K,M,M,M,H)]
    products=[1,1,1,1,1]
    for a in roots:
        P,rem=quo_rem([d*pow(429,-1,p)%p for d in D],[-a%p,1],p)
        assert not rem and len(P)==6 and P[-1]==1 and P[0]
        fs=forms(P)
        rows=[[[horner(f,L,p) for f in row] for row in fs] for L in range(34)]
        R=[];raw=[]
        for q,deg in [(1,20),(2,32)]:
            samples=[determinant(sylvester(y[0],y[q],0),p) for y in rows]
            R0=interp(samples[:deg+1],p)
            assert len(R0)==deg+1 and all(horner(R0,L,p)==r for L,r in enumerate(samples))
            Q,rem=quo_rem(R0,pivot,p)
            assert not rem and len(Q)==deg-9
            R.append(Q); raw.append(R0)
        assert gcd(*R,p)==[1]
        F5=[i%p for i in DORMANT]
        assert len(trim(F5))==6 and gcd(raw[0],F5,p)==[1]
        gates=[R[0][-1],R[1][-1],determinant(sylvester(*R,0),p),
               determinant(sylvester(raw[0],F5,0),p),horner(raw[0],5*pow(3,-1,p)%p,p)]
        assert all(gates)
        for i,u in enumerate(gates):
            products[i]=products[i]*u%p
        print("split",p,"omitted root",a,"gates",gates)
    print("affine-sixth products",p,products)

if __name__=="__main__":
    symbolic_audit()
    structural()
    for p in SPLITS:
        checks(p)
