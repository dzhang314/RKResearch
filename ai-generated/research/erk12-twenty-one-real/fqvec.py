"""Eight-dimensional tower over Q(V), via s^4-S*s²+P=0 and t²=S-s²."""
from flint import fmpq_poly as Poly, fmpq as FQ
from functools import cache
Z=Poly(); O=Poly([1]); V=Poly([0,1])
def primitive(ns,d):
    if not any(ns):return list(ns),O
    if d==O:return list(ns),O
    lc=d.leading_coefficient()
    if d.degree()==0:return [n/lc for n in ns],O
    d=d/lc
    ns=[n/lc for n in ns]
    G=d
    for n in ns:
        if n:
            G=G.gcd(n)
            if G.degree()<=0:break
    if G.degree()>0:ns=[n//G for n in ns];d=d//G
    return ns,d
BASE=231*V**4-154*V**2+11
alphaNum=231*V**6-105*V**2+10
SN=alphaNum-V**2*BASE
PN=(11*alphaNum-10*BASE)//(231*V**2)
assert (11*alphaNum-10*BASE)==PN*(231*V**2)
# basis 0,1,2,3 are 1,s,s²,s³; 4..7 multiplied by t.
Mterms={}
def s_powers():
    z=[([Z]*k+[O]+[Z]*(3-k),O)for k in range(4)]
    for i in range(4,9):
        a,A=z[i-2];b,B=z[i-4]
        z.append(primitive([SN*x*B-PN*y*A for x,y in zip(a,b)],BASE*A*B))
    return z
SP=s_powers()
for i in range(8):
    for j in range(8):
        a,b=i%4+j%4,i//4+j//4
        if b<2:
            n,d=SP[a]; Mterms[i,j]=([Z]*4+n if b else n+[Z]*4,d)
        else:
            n,d=SP[a];m,e=SP[a+2]
            Mterms[i,j]=primitive([SN*x*e-y*d*BASE for x,y in zip(n,m)]+[Z]*4,BASE*d*e)
# All monomial products share one fixed polynomial denominator.
DEN=O
for ns,d in Mterms.values():DEN=(DEN*d)//DEN.gcd(d)
MS={ij:[(k,n*(DEN//d))for k,n in enumerate(ns) if n]for ij,(ns,d)in Mterms.items()}
class K:
    __slots__=('n','d')
    def __init__(self,v=0,d=None):
        if isinstance(v,K):self.n,self.d=v.n,v.d;return
        ns=list(v)if isinstance(v,(tuple,list))else [Poly([v])if not isinstance(v,Poly)else v]+[Z]*7
        self.n,self.d=primitive(ns,O if d is None else d)
    def __bool__(self):return any(self.n)
    def __neg__(a):return K([-v for v in a.n],a.d)
    def __add__(a,b):
        b=K(b)
        if not a:return b
        if not b:return a
        if a.d==b.d:return K([x+y for x,y in zip(a.n,b.n)],a.d)
        g=a.d.gcd(b.d);d=a.d//g;e=b.d//g
        return K([x*e+y*d for x,y in zip(a.n,b.n)],a.d*e)
    __radd__=__add__
    def __sub__(a,b):return a+-K(b)
    def __rsub__(a,b):return K(b)+-a
    def __mul__(a,b):
        b=K(b)
        if not a or not b:return K()
        if not any(a.n[1:]):return K([a.n[0]*z for z in b.n],a.d*b.d)
        if not any(b.n[1:]):return K([b.n[0]*z for z in a.n],a.d*b.d)
        T=[Z]*8
        for i,x in enumerate(a.n):
            if not x:continue
            for j,y in enumerate(b.n):
                if not y:continue
                XY=x*y
                for k,v in MS[i,j]:T[k]=T[k]+XY*v
        return K(T,a.d*b.d*DEN)
    __rmul__=__mul__
    def __eq__(a,b):
        t=K(b);return a.n==t.n and a.d==t.d
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        if n==0:return K(1)
        half=a**(n//2)
        return half*half*a if n%2 else half*half
    def inv(a):
        assert a
        if not any(a.n[1:]):return K(a.d,a.n[0])
        conj=lambda ns: K(ns,a.d)
        if any(a.n[4:]):
            m=conj(a.n[:4]+[-x for x in a.n[4:]])
        elif a.n[1] or a.n[3]:
            m=conj([a.n[0],-a.n[1],a.n[2],-a.n[3]]+[Z]*4)
        else:
            m=K([a.n[0]*BASE+a.n[2]*SN,Z,-a.n[2]*BASE,Z]+[Z]*4,a.d*BASE)
        nm=m*a
        return m*nm.inv()
    def __truediv__(a,b):return a*K(b).inv()
    def __rtruediv__(a,b):return K(b)*a.inv()
    def degrees(a):return (a.d.degree(), [n.degree()for n in a.n])
    def show(a):return (str(a.d), [str(n)for n in a.n])
IN=K(1)
S=K([Z,O]+[Z]*6)
T=K([Z]*4+[O]+[Z]*3)
U=K(V)
assert S**4==K(SN,BASE)*S*S-K(PN,BASE) and T*T==K(SN,BASE)-S*S
assert (1+S+T*U).inv()*(1+S+T*U)==IN
