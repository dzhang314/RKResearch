"""Exact active fifth and seventh proof. Stdlib arithmetic only; no floating point."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

D=[1,-27,225,-825,1485,-1287,429]
D5=[1071875,183750,-617750,-212200,68475,29578]
D6=[-1071875,-643125,250250,191950,-14775,-13753,1296]
SPLITS={1237:[184,435,507,731,803,1054],1361:[228,425,610,752,937,1134]}
J,K,M,H,T,B=[1,1],[5,3],[5,4],[5,2],[5,1],[-35,1]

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

def forms():
    E=[product(5,J,T,H,K,M),product(-54,J,T,H,K,M),
       product(1350,J,H,K,M),product(-19800,J,K,M),
       product(178200,J,M),product(-926640,J),[432432]]
    F=[
      product(5,T,K,M,[26796875,6890625,-17981250,-7206250,2719375,1350525,-82440,-85748,1296]),
      product(54,B,T,K,M,[765625,328125,-454375,-285125,25050,42620,648]),
      product(-1350,B,K,M,[765625,437500,-413750,-354500,-13575,35920,11788]),
      product(19800,B,K,M,[153125,48125,-96375,-46725,5350,8284]),
      product(-178200,B,K,M,[30625,-4375,-17775,-2405,3218]),
      product(926640,B,M,[30625,-6125,-18625,-295,2636]),
      product(-2162160,B,[30625,-9375,-17175,675,2234])]
    return E,F

def head(L,one,z):
    j=L+1;k0=3*L+5;m0=4*L+5
    U=12*L/(5*j);V=36*L**2/(5*j*m0);Z=24*L**3/(5*j*k0*m0)
    V3=[-Z,V,-U,one];V4=mul([-one,one],V3)
    Q=[z,-Z/2,V/3,-U/4,one/5]
    return V3,V4,Q

def symbolic():
    L,one,z=RF([0,1]),RF(1),RF(0)
    j,k0,m0,h=L+1,3*L+5,4*L+5,2*L+5
    V3,V4,Q=head(L,one,z)
    X=(35-L)/(5*(L+5))
    A1=[-L/15-1,(L+5)/6]
    Q1=add(mul(A1,Q),mul([z,-L/30],V4))
    assert sum(Q)==(L-5)*(2*L-5)/(5*j*k0*m0)
    assert horner(V3,X)==-RF(D6)/(125*j*(L+5)**3*k0*m0)
    assert horner(A1,X)==(5-3*L)/30
    assert horner(Q1,X)==(-(L-35)*(L-5)*(3*L-5)*RF(D5)/
                      (93750*j*(L+5)**5*k0*m0))
    d=144*L**6*(L-5)*(2*L-5)
    Qinv=[
       125*j*(L+5)*(2*L+3)*k0*m0/(24*L**4*(2*L-5)),
       -5*j*h*k0**2*m0*(8*L**3+100*L**2-725*L-625)/(72*L**5*(L-5)*(2*L-5)),
       25*j*(L+5)*h*k0**2*m0**2*(2*L**2-15*L-5)/d,
       125*j**2*(L+5)*h*k0**2*m0**2/d]
    assert qr_monic(mul(Q,Qinv),V4,z)[1]==[one]
    E,F_=forms()
    R=Qinv
    fden=33750000*L**6*(L+5)**8*(2*L-5)*k0*m0
    for i,di in enumerate(D):
        y=R[3] if len(R)==4 else z
        assert di*y==RF(E[i])*25*j*k0*m0*L**i/d
        a=di*(horner(A1,X)*X**i-horner(Q1,X)*horner(R,X))
        assert a==RF(F_[i])*L**i*(3*L-5)*RF(D6)/fden
        R=qr_monic([z,*R],V4,z)[1]
    print("exact normalized head inverse, active sixth profiles and two terminal coefficient rows: OK")

def power(a,n):
    z=[1]
    for _ in range(n):z=mul(z,a)
    return z

def bareiss(M):
    M=[r[:] for r in M]
    n=len(M);prior=1; sign=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if M[j][i]),None)
        if j is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        pivot=M[i][i]
        for a in range(i+1,n):
            for b in range(i+1,n):
                v=M[a][b]*pivot-M[a][i]*M[i][b]
                M[a][b],r=divmod(v,prior);assert not r
            M[a][i]=0
        prior=pivot
    return sign*M[-1][-1]

def exact_resultant(R):
    E,F_=forms()
    assert len(R)==39 and R[-1]
    # Degree weight identity in a 6+6 Sylvester determinant.
    assert all(len(v)-1<=6-i for i,v in enumerate(E))
    assert all(len(v)-1<=11-i for i,v in enumerate(F_))
    constant=-6565616040742073287091159040
    factors=product(constant,power([0,1],6),power(T,7),power(K,4),
                    power(M,5),power([-5,2],6),R)
    assert len(factors)==67
    for L in range(-33,34):
        values=[[int(horner(f,L)) for f in row] for row in (E,F_)]
        assert bareiss(sylvester(*values,0))==horner(factors,L)
    print("characteristic-zero degree-66 Sylvester identity at 67 exact integer evaluations: OK")

def field(p,pol):
    modulus=trim([v%p for v in pol])
    class Q:
        def __init__(self,a=0):
            if isinstance(a,Q):self.v=a.v
            else:self.v=quo_rem(trim([x%p for x in ([a] if isinstance(a,int) else a)]),modulus,p)[1]
        def __add__(self,b):return Q(plus_mod(self.v,Q(b).v,1,p))
        __radd__=__add__
        def __neg__(self):return Q([-v for v in self.v])
        def __sub__(self,b):return self+(-Q(b))
        def __rsub__(self,b):return Q(b)-self
        def __mul__(self,b):return Q(mul_mod(self.v,Q(b).v,p))
        __rmul__=__mul__
        def __truediv__(self,b):return self*Q(inverse(Q(b).v,modulus,p))
        def __rtruediv__(self,b):return Q(b)/self
        def __pow__(self,k):
            o=Q(1)
            while k:
                if k&1:o=o*self
                self=self*self;k//=2
            return o
        def __eq__(self,b):return self.v==Q(b).v
        def unit(self):return gcd(self.v,modulus,p)==[1]
    return Q

def qr_field(a,b):
    a=trim(a);K=type(b[-1]);z,one=K(0),K(1);iv=one/b[-1]
    q=[z]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b);t=a[-1]*iv;q[i]=t
        a=add(a,[z]*i+[-t*x for x in b])
    return trim(q),a

def gcd_field(a,b):
    while b:
        a,b=b,qr_field(a,b)[1]
    return [x/a[-1] for x in a]

def inv_x(a,b):
    K=type(b[-1]);one=K(1)
    c,d=[one],[]
    while b:
        q,r=qr_field(a,b);a,b=b,r
        c,d=d,add(c,[-x for x in mul(q,d)])
    assert len(a)==1
    return [x/a[0] for x in c]

def col_det(cols,h,z,one):
    dim=len(h)-1
    r=[qr_monic(a,h,z)[1] for a in cols]
    r=[v+[z]*(dim-len(v)) for v in r]
    return ring_det([list(v) for v in zip(*r)],z,one)

def sixth_special():
    for p,roots in SPLITS.items():
        assert roots==[i for i in range(p) if horner(D,i,p)==0]
        Q=field(p,[0,1]);z,one=Q(0),Q(1);L=5*one/3
        V3,_,P=head(L,one,z)
        repeat=[]
        for t in roots:
            Dt=[Q(c*pow(t,j,p)) for j,c in enumerate(D)]
            Dt,rem=qr_monic(Dt,[-one,one],z);assert not rem
            d=col_det([Dt,P,[z,*P]],V3,z,one)
            assert d.unit()
            repeat.append(d.v[0])
        assert D5[-1]%p
        Q=field(p,D5);L=Q([0,1]);z,one=Q(0),Q(1)
        assert all(f.unit() for f in (L,L+1,3*L+5,4*L+5,L+5,L-5,L-35,3*L-5))
        V3,V4,P=head(L,one,z)
        X=(35-L)/(5*(L+5))
        assert X.unit()
        dormant=[]
        for r in roots:
            t=Q(r)/X
            Dt=[c*t**j for j,c in enumerate(D)]
            d=col_det([Dt,P,[z,*P],[z,z,*P]],V4,z,one)
            assert d.unit()
            dormant.append(d.v)
        print("exceptional sixth split",p,repeat,sha256(repr(dormant).encode()).hexdigest())

def irreducible38(R,p):
    assert len(R)==39 and R[-1]%p
    assert p>2 and not any(p%d==0 for d in range(2,isqrt(p)+1))
    Q=field(p,R);x=Q([0,1]);y=x
    for i in range(1,39):
        y=y**p
        if i in (2,19):
            assert (y-x).unit()
    assert y==x
    return Q

def seventh(R):
    formE,formF=forms()
    for p in (197,251,271):
        Q=irreducible38(R,p);z,one,L=Q(0),Q(1),Q([0,1])
        E,F_=[[horner(c,L) for c in row] for row in (formE,formF)]
        assert E[-1].unit() and 432432%p
        Ypol=gcd_field(E,F_);assert len(Ypol)==2
        Y=-Ypol[0]
        assert all(v.unit() for v in (L,L+1,3*L+5,4*L+5,L+5,L-5,L-35,3*L-5,2*L-5,Y))
        t=Y/L;u=(35-L)/(5*(L+5))
        V3,V4,QQ=head(L,one,z)
        V5=mul([-u,one],V4)
        DT=[x*t**i for i,x in enumerate(D)]
        S=qr_monic(mul(inv_x(QQ,V4),DT),V4,z)[1];assert len(S)<=3
        k=-L/30;m=2*k;ell=(L+5)/6
        A1=[m-1,ell]
        R2=[-2*L**2/(35*(L-5)),L*(L+5)/(7*(L-5)),-5*(L+5)/(7*(L-5))]
        A2=add(R2,[-m,-ell])
        W=add(QQ,[c*(k*u/horner(A1,u)) for c in V4])
        assert horner(V3,u).unit() and horner(W,u).unit()
        assert horner(DT,u)==horner(S,u)*horner(W,u)
        assert gcd_field(DT,V5)==[one]
        inv=inv_x([z,*W],V5)
        H=[modrat(a,p)*t**i for i,a in enumerate(shifted_legendre7())]
        h=qr_monic(mul(H,inv),V5,z)[1];assert len(h)==5 and h[-1].unit()
        J6=prime_poly(V5,1,z);J7=prime_poly(V5,2,z)
        a=qr_monic(mul(J7,inv),V5,z)[1]+[z]*5
        eta=-a[4]/h[4];B3=add(a[:5],[eta*x for x in h]);assert len(B3)<=4
        B2=add(A2,[-u*x for x in A1])
        F1=add(mul(S,J6[1:]),[-x for x in mul(DT,B2)])
        C7=add(J7,[eta*x for x in H]);assert C7[0]==0
        F2=add(mul(S,C7[1:]),[-x for x in mul(DT,B3)])
        F1,r1=qr_monic(F1,V5,z);F2,r2=qr_monic(F2,V5,z)
        assert not r1 and not r2
        assert len(F1)<=4 and len(F2)<=5
        F1+=[z]*(4-len(F1));F2+=[z]*(5-len(F2))
        det=ring_det(sylvester(F1,F2,z),z,one)
        assert det.unit()
        print("degree-38 residue field",p,"unique Y, prior clocks/leak paid, seventh determinant",det.v)

if __name__=="__main__":
    R=json.loads(Path(__file__).with_name("residual38.json").read_text())
    symbolic()
    exact_resultant(R)
    sixth_special()
    seventh(R)
