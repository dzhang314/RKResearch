"""Independent standard-library coefficient expansion; no algebra package."""
from fractions import Fraction as F

zero=(0,0,0)

def padd(p,q):
    out=p.copy()
    for m,v in q.items():
        out[m]=out.get(m,0)+v
    return {m:v for m,v in out.items() if v}

def pmul(p,q):
    out={}
    for x,a in p.items():
        for y,b in q.items():
            m=tuple(i+j for i,j in zip(x,y))
            out[m]=out.get(m,0)+a*b
    return {m:v for m,v in out.items() if v}

class Rat:
    """Sparse numerator, explicit powers of a small list of denominator factors."""
    def __init__(self,p,e=None):
        self.p = p if isinstance(p,dict) else ({zero:F(p)} if p else {})
        self.e = e if e is not None else (0,)*len(factors)

    def __neg__(self):
        return Rat({m:-v for m,v in self.p.items()},self.e)

    def __add__(self,other):
        if not isinstance(other,Rat): other=Rat(other)
        e=tuple(max(i,j) for i,j in zip(self.e,other.e))
        def lift(q):
            p=q.p
            for key,j,k in zip(factors,q.e,e):
                for _ in range(k-j): p=pmul(p,factors[key])
            return p
        return Rat(padd(lift(self),lift(other)),e)

    __radd__=__add__
    def __sub__(self,other):
        return self+-other

    def __rsub__(self,other):
        return other+-self

    def __mul__(self,other):
        if not isinstance(other,Rat): other=Rat(other)
        return Rat(pmul(self.p,other.p),tuple(i+j for i,j in zip(self.e,other.e)))

    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        acc=Rat(1)
        for _ in range(n): acc=acc*self
        return acc

    def __eq__(self,other):
        return not (self-other).p

def inv(*keys):
    return Rat(1,tuple(keys.count(k) for k in factors))

one={zero:F(1)}
B={(1,0,0):F(1)}
C={(0,1,0):F(1)}
Z={(0,0,1):F(1)}
def neg(x): return {m:-v for m,v in x.items()}
factors={
    "b":B,"c":C,
    "b1":padd(B,neg(one)),"b2":padd(B,{zero:F(-2)}),
    "2b1":padd({(1,0,0):F(2)},neg(one)),
    "z1":padd(Z,neg(one)),"bz":padd(B,neg(Z)),
    "c1":padd(C,neg(one)),"cb":padd(C,neg(B)),
}
b,c,z=Rat(B),Rat(C),Rat(Z)
Da=F(1,6)
Db=F(1,6)*b**3*(b-2)*(z-1)*inv("bz","2b1")
iDb=6*(b-z)*(2*b-1)*inv("b","b","b","b2","z1")
assert Db*iDb==1
X=(F(1,6)*b**3-Db)*inv("b1")
db=F(1,2)*b-X*inv("b")
Lc=F(3,2)+(c-1)*(b-F(1,2))*inv("z1")
weights=(
    (c-b)*(c-z)*inv("b1","z1"),
    (c-1)*(c-z)*inv("b1","bz"),
    -(c-1)*(c-b)*inv("z1","bz"),
)
L5=sum(t*v for t,v in zip(weights,(
    F(9,5), (X+db*b**4-F(1,5)*b**5)*iDb, 1+b+b*b,
)))
K2=sum(t*v for t,v in zip(weights,(
    F(1,2)*(1-z), db*(b-z)+X*Da*(1-z)*iDb,
    -Da*(1-z)*inv("b1")+Db*(b-z)*inv("b","b1"),
)))
a=L5-(1+b+c)*Lc+(b+c+b*c)
p=-(F(1,5)*c**5-F(1,4)*(1+b+c)*c**4+
    F(1,3)*(b+c+b*c)*c**3-F(1,2)*b*c**3)
m1=a*F(1,2)*c*c
m2=a*F(1,3)*c**3+p
m3=a*F(1,4)*c**4+p*Lc
r1=(m3-(b+c)*m2+b*c*m1)*inv("b1","c1")
rb=-(m3-(1+c)*m2+c*m1)*inv("b","b1","cb")
rc=(m3-(1+b)*m2+b*m1)*inv("c","c1","cb")
res=r1*a*Da*(1-z)+rb*a*Db*(b-z)+rc*p*(c-z)-a*p*K2
w=b*b*c+b*b-4*b*c+b+c
want=-F(1,200)*c**3*(b-c)*(z-c)**2*(c-1)*w**2*inv("b2","b2","2b1","z1")
assert res==want
assert a==F(1,10)*(z-c)*((4*b*b-13*b+4)*c+b*b+b)*inv("b2","z1")
assert p==-F(1,60)*c**3*(5*b*c-10*b-3*c*c+5*c)
print("formal undivided three-variable residual and fixed primitive factorizations verified")
