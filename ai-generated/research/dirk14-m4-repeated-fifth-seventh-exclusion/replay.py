"""Exact repeated fifth/seventh obstruction, standard library only."""
from fractions import Fraction as F
from functools import lru_cache

D=[1,-27,225,-825,1485,-1287,429]
SPLITS={1237:[184,435,507,731,803,1054],1361:[228,425,610,752,937,1134]}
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

def ring_det(A,zero,one):
    """Division-free expansion; at most 7 x 7 in this proof."""
    n=len(A)
    @lru_cache(None)
    def rec(mask):
        i=mask.bit_count()
        if i==n:
            return one
        out=zero
        k=0
        for j in range(n):
            if not mask>>j&1:
                term=A[i][j]*rec(mask | 1<<j)
                out=out+term if k%2==0 else out-term
                k+=1
        return out
    return rec(0)

def qr_monic(a,b,zero):
    assert b[-1]==1
    a=trim(a)
    q=[zero]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b);t=a[-1];q[j]=t
        a=add(a,[zero]*j+[-t*x for x in b])
    return trim(q),a

def prime_poly(a,j,zero):
    return [zero]*(j+1)+[v/(j+i+1) for i,v in enumerate(a)]

def symbolic_polys(L,zero,one):
    V3=[L/5-one/14,9*one/14-L,L-3*one/2,one]
    I=[(70*L-27)/840,(140-140*L)/840,-one/6]
    A1=[(588*L**2-280*L+25)/1764000,560*L/1764000]
    A2=[(-1372*L**2+560*L-25)/12348000,
         (6860*L**2-4760*L+225)/12348000,6720*L/12348000]
    U1=[(15-42*L)/420,(84*L-70)/420,one/6]
    U2=[(10-28*L)/420,(70*L-55)/420,one/7]
    return V3,I,A1,A2,U1,U2

class LP:
    """A polynomial in the formal lambda, exact rational coefficients."""
    def __init__(self,p=0):
        if isinstance(p,LP):
            self.v=p.v
        else:
            self.v=trim([F(x) for x in (p if isinstance(p,list) else [p])])
    def __add__(self,r):return LP(add(self.v,LP(r).v))
    __radd__=__add__
    def __neg__(self):return LP([-x for x in self.v])
    def __sub__(self,r):return self+(-LP(r))
    def __rsub__(self,r):return LP(r)+(-self)
    def __mul__(self,r):return LP(mul(self.v,LP(r).v))
    __rmul__=__mul__
    def __truediv__(self,r):return LP([x/F(r) for x in self.v])
    def __pow__(self,k):
        out=LP(1)
        for _ in range(k):out=out*self
        return out
    def __eq__(self,r):return self.v==LP(r).v

def symbolic_T():
    z,one,L=LP(0),LP(1),LP([0,1])
    V,I,A,B,U,Z=symbolic_polys(L,z,one)
    v4=mul(V,[-one,one]);j1=prime_poly(v4,1,z);j2=prime_poly(v4,2,z)
    x2m2=[z,z,one,-2*one,one]
    assert j1==mul(x2m2,U) and j2==mul([z,*x2m2],Z)
    def div_v(f):
        return qr_monic(f,V,z)
    # U1 and U2 have the exact I-dependent affine and quadratic head reads.
    assert div_v(mul(I,mul([z,-one,one],U)))[1]==A
    assert div_v(mul(I,mul([z,z,-one,one],Z)))[1]==B
    assert add(mul(B,j1),[-v for v in mul(A,j2)])==mul(
        mul(x2m2,V),[(1372*L**2-560*L+25)/24696000,1120*L/24696000])
    assert ring_det(sylvester(U,Z,z),z,one)==(14*L-5)*(14*L+5)**2/1037232000
    assert A[0]==(14*L-5)*(42*L-5)/1764000
    assert B[0]==-(14*L-5)*(98*L-5)/12348000
    assert V[0]==(14*L-5)/70 and sum(V)==(14*L+5)/70
    # For D_t(x)=sum_{j>=1} d_j t^j (1+...+x^{j-1}), form the septic
    # coefficient of each t^j independently in Q[L]. No unknown is reduced.
    T=[z]
    N,Bd=560*L-1372*L**2-25,1120*L
    for j,dj in enumerate(D[1:],1):
        Dj=[dj*one]*j
        Qj=div_v(mul(Dj,I))[1]
        f=add(mul(A,Dj),[-v for v in mul(mul([z,-one,one],U),Qj)])
        R,rem=div_v(f)
        assert not rem and len(R)<=4
        T.append(sum(c*N**i*Bd**(3-i) for i,c in enumerate(R)))
    assert all(len(tj.v)<=8 for tj in T)
    assert [len(tj.v) for tj in T].count(8)==1 and len(T[6].v)==8
    assert T[6].v[-1]==F(-6594932344,25)
    print("septic exact degree <=7 with leading coefficient -6594932344*t^6/25")
    return T

def modrat(a,p):
    a=F(a)
    return (a.numerator*pow(a.denominator,-1,p))%p

def plus_mod(a,b,scale,p):
    return trim([x%p for x in add(a,[scale*y for y in b])])

def mul_mod(a,b,p):
    return trim([x%p for x in mul(a,b)])

def inverse(a,b,p):
    c,d=[1],[]
    while b:
        q,r=quo_rem(a,b,p)
        a,b=b,r
        c,d=d,plus_mod(c,mul_mod(q,d,p),-1,p)
    assert len(a)==1
    return [x*pow(a[0],-1,p)%p for x in c]

def shifted_legendre7():
    x0,x1=[F(1)],[F(-1),F(2)]
    prev,cur=x0,x1
    for n in range(1,7):
        nxt=[x/(n+1) for x in add(product(2*n+1,[-1,2],cur),product(-n,prev))]
        prev,cur=cur,nxt
    return add(prev,cur)

def test(p,t,roots,T):
    tp=[sum(modrat(tj.v[i],p)*pow(t,j,p) for j,tj in enumerate(T) if i<len(tj.v))%p
        for i in range(8)]
    assert len(trim(tp))==8 and tp[-1]==modrat(F(-6594932344,25),p)*pow(t,6,p)%p

    class Q:
        def __init__(self,a=0):
            if isinstance(a,Q):
                self.v=a.v
            else:
                b=[a] if isinstance(a,int) else a
                self.v=quo_rem(trim([x%p for x in b]),tp,p)[1]
        def __add__(self,b):return Q(plus_mod(self.v,Q(b).v,1,p))
        __radd__=__add__
        def __neg__(self):return Q([-c for c in self.v])
        def __sub__(self,b):return self+(-Q(b))
        def __rsub__(self,b):return Q(b)-self
        def __mul__(self,b):return Q(mul_mod(self.v,Q(b).v,p))
        __rmul__=__mul__
        def __truediv__(self,b):return self*Q(inverse(Q(b).v,tp,p))
        def __rtruediv__(self,b):return Q(b)/self
        def __pow__(self,k):
            z=Q(1)
            for _ in range(k):z=z*self
            return z
        def __eq__(self,v):return self.v==Q(v).v
        def unit(self):return gcd(self.v,tp,p)==[1]

    z,one,L=Q(0),Q(1),Q([0,1])
    V3,I,A1,A2,*_=symbolic_polys(L,z,one)
    v4=mul(V3,[-one,one])
    U1,U2,U3=[prime_poly(v4,i,z) for i in (1,2,3)]
    dt=[Q(a*pow(t,j,p)) for j,a in enumerate(D)]
    def qr(a,b):
        return qr_monic(a,b,z)
    Dt,rem=qr(dt,[-one,one]);assert not rem
    Qt=qr(mul(Dt,I),V3)[1]

    assert L.unit() and (14*L-5).unit() and (14*L+5).unit()
    u=(560*L-1372*L**2-25)/(1120*L)
    assert all(k.unit() for k in [u,u-1,horner(V3,u),horner(A1,u),horner(U1,u)])
    # No earlier proper clock other than the fixed repeated t can itself be a D root.
    for a in roots:
        if t==a:continue
        y=Q(a*pow(t,-1,p)%p)
        assert horner(V3,y).unit() and (u-y).unit()

    B2=add(A2,[-u*a for a in A1])
    assert B2[0].unit()  # first active origin at the seventh is impossible
    H=[Q(modrat(a,p)*pow(t,i,p)) for i,a in enumerate(shifted_legendre7())]
    h1=sum(H);assert h1.unit()
    j6=add(U2,[-u*a for a in U1]);j7=add(U3,[-u*a for a in U2])
    corr=add(j7,[-sum(j7)/h1*h for h in H])
    assert corr[0]==0
    q,rem=qr(corr[1:],[-one,one]);assert not rem
    B3=qr(mul(I,q),V3)[1]
    B3=add(B3,mul([(horner(corr,u)*horner(A1,u)/horner(U1,u)-horner(B3,u))/horner(V3,u)],V3))
    O0,rem=qr(j6,[-one,one]);assert not rem
    O1,rem=qr(corr,[-one,one]);assert not rem
    F1=add(mul(Qt,O0),[-k for k in mul([z,*Dt],B2)])
    F2=add(mul(Qt,O1),[-k for k in mul([z,*Dt],B3)])
    strip=mul([z,*V3],[-u,one])
    F1,r1=qr(F1,strip);F2,r2=qr(F2,strip)
    assert not r1 and not r2
    assert len(F1)<=4 and len(F2)<=5
    F1=F1+[z]*(4-len(F1));F2=F2+[z]*(5-len(F2))
    r=ring_det(sylvester(F1,F2,z),z,one)
    assert r.unit()
    print("split",p,"fixed contact",t,"unit resultant coefficients",r.v)

if __name__=='__main__':
    T=symbolic_T()
    for p,roots in SPLITS.items():
        assert roots==[i for i in range(p) if horner(D,i,p)==0] and 429%p
        for t in roots:
            test(p,t,roots,T)
