"""Outward certificate of a regular moving-rank locus and literal tail failure."""
from flint import arb,fmpq,ctx
from itertools import combinations,permutations
from fractions import Fraction
from gates import (exact_chart,evaluate,D,live,mul,prod,hull,I,J,num)
def Q(x,y=None):
    if y is not None:return fmpq(x,y)
    if isinstance(x,str):
        r=Fraction(x)
        return fmpq(r.numerator,r.denominator)
    return fmpq(x)
ctx.prec=384

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(arb(0),arb(0)) if g is None else tuple(map(arb,g))
    def __neg__(self):return Jet(-self.v,[-x for x in self.g])
    def __add__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v+w.v,[a+b for a,b in zip(self.g,w.g)])
    __radd__=__add__
    def __sub__(self,w):return self+(-w)
    def __rsub__(self,w):return -self+w
    def __mul__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v*w.v,[a*w.v+self.v*b for a,b in zip(self.g,w.g)])
    __rmul__=__mul__
    def __truediv__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        assert live(w)
        h=self.v/w.v
        return Jet(h,[(a-h*b)/w.v for a,b in zip(self.g,w.g)])
    def __rtruediv__(self,w):return Jet(w)/self
    def __pow__(self,k):
        assert k>=0
        y=Jet(1)
        for _ in range(k):y*=self
        return y

CENTRE=list(map(Q,[
    "-0.587332799315129603835833168370799496269338363785964",
    "0.150663298196780324269176144017522654354475584639673",
]))
PRE=[[Q(x)for x in row]for row in [
    ("-0.00281139546270038126603430428034929311142363",
     "-0.01247552080924298230771397879931409684454336"),
    ("-0.02699605235991697772413861472253253830299450",
     "-0.09612694384225784280469450566317175595139348"),
]]
T,V=Q(12,25),Q(39,100)
RAD=Q(1,10**32)
DOT=lambda a,b:sum(x*y for x,y in zip(a,b))
def det(A):
    return sum(((-1)**sum(p[i]>p[j]for i in range(len(A))for j in range(i+1,len(A)))*
                product(A[i][p[i]]for i in range(len(A))))
               for p in permutations(range(len(A))))
def product(a):
    p=1
    for x in a:p*=x
    return p
def box(c,r):return arb(c)+arb(0,r)

def rational_test():
    # Independent direct quotient arithmetic for a rational point distinct from the slice.
    from flint import fmpq_poly,fmpq_mat
    r,s,t,v=map(Q,("-1/2","-1/3","1/3","51/100"))
    f,data=exact_chart((r,s,t,v))
    P,H,kap,L,W,u,R0,g,C,S,M,mu,pu=data
    assert u==Q(1237838263290730,2536886881044829)
    PX=fmpq_poly([0,1])
    X=(PX*PX-1)*(PX-u)*(PX-r)*(PX-s)
    HP=fmpq_poly(L);WP=fmpq_poly(W)
    mat=fmpq_mat([[((WP*PX**i)%HP)[j]for i in range(7)]for j in range(7)])
    def integ(p):return sum((d/(i+1)for i,d in enumerate(p.coeffs())if not i%2),Q(0))
    def nn(p):
        j=(p.integral()(1)-p.integral())/2
        return fmpq_poly([integ(fmpq_poly(L[i+1:])*j)for i in range(7)])
    def quotient(p):return mat.solve(fmpq_mat([[(p%HP)[i]]for i in range(7)]))
    expected=[]
    for p in (X,PX*X,(PX*PX-1)*(PX-u)*(PX-r),(PX*PX-1)*(PX-u)*(PX-s)):
        n=nn(p)
        expected.append([quotient(n*PX**j)[6,0]for j in range(3)]+[n(r)/HP.derivative()(r)])
    assert expected==C
    assert S==[s**i/WP(s)-sum(quotient(PX**i)[j,0]*s**j for j in range(7))for i in range(3)]+[-HP(s)/((s-r)*HP.derivative()(r))]
    print("Independent exact rational quotient replay agrees on all four input actions and the s-control.",flush=True)

def contract():
    assert det(PRE)
    PB=[box(c,RAD)for c in CENTRE]
    f,_=exact_chart(tuple(map(arb,[*CENTRE,T,V])))
    df,db=exact_chart((Jet(PB[0],(1,0)),Jet(PB[1],(0,1)),Jet(T),Jet(V)))
    M=[list(map(arb,r))for r in PRE]
    for i in range(2):
        assert abs(DOT(M[i],f))<arb(RAD/2)
        assert sum(abs((i==j)-DOT(M[i],[x.g[j]for x in df]))for j in range(2))<arb(Q(1,4))
    boxes=[f0 for f0 in PB]
    print("Two-dimensional closed-box contraction: centre displacement < radius/2, full derivative norm < 1/4.",flush=True)
    d=tuple([x.v for x in p]if isinstance(p,list)and p and isinstance(p[0],Jet)
            else [[y.v for y in x]for x in p]if isinstance(p,list)and p and isinstance(p[0],list)
            else p.v if isinstance(p,Jet)else p for p in db)
    return boxes,d

def tail(r,s,T,V,data):
    P,H,kap,L,W,u,R0,g,C,S,A0,mu,pv=data
    eps=Q(1,10**24)
    qc=list(map(Q,[
        "-0.870371537041629610364724501061363416",
        "-0.202053326927161762294676429193669652",
         "0.449703735957872777147395825953568848",
         "0.865357313944472673254785566720836394",
    ]))
    roots=[]
    for b in qc:
        a0,a1=arb(b-eps),arb(b+eps)
        assert evaluate(P,a0)*evaluate(P,a1)<0
        roots.append(box(b,eps))
    forbidden=[arb(Q(1,5)),arb(Q(3,5)),arb(Q(3,5)).sqrt(),-arb(Q(3,5)).sqrt()]
    clocks=list(map(arb,[-1,1]))+[r,s,T,V,u,*roots]+forbidden
    assert all(abs(a-b)>arb(Q(1,100))for a,b in combinations(clocks,2))
    assert all(-1<a<1 for a in [r,s,T,V,u,*roots])
    assert all(live(evaluate(kap,x))and live(evaluate(D(H),x))
               for x in [arb(-1),arb(1),r,s,T,V,*roots])
    assert live(evaluate(H,u))
    assert live(I(prod([-arb(1),arb(0),arb(1)],hull(arb(Q(1,5)),arb(Q(3,5)),u))))
    assert all(live(x)for x in [A0,mu,pv,det([*C[:3],S]),DOT(S,[R0,arb(1),arb(0),g])])
    print("Four uniform, simple real quartic isolators; every distinct-site gap > 1/100; all weights, restores and normalized-rank pivots live.",flush=True)
    print("The true non-repeated s-control remains independent on the two-input kernel.",flush=True)
    cats=[r,*roots]
    HH=[(R0+x)/evaluate(W,x)+(g if i==0 else 0)for i,x in enumerate(cats)]
    signs=[]
    for i,j in permutations(range(5),2):
        y,z=(1+cats[i])/2,(1+cats[j])/2
        assert live(y-z) and live(3*z-y) and live(3*y-z)
        test=HH[i]*z*z*(3*y-z)-HH[j]*y*y*(3*z-y)
        assert abs(test)>arb(Q(1,20))
        signs.append('+' if test>0 else '-')
    print("Necessary actual last-two contact fails on every one of the 20 ordered last pairs; all |residual| > 1/20.",flush=True)
    print("Contact signs in lexicographic (last,penultimate) order:",''.join(signs),flush=True)

if __name__=="__main__":
    rational_test()
    (r,s),data=contract()
    tail(r,s,arb(T),arb(V),data)
