"""Outward exact contraction for the four selected original compatibility gates."""
from fractions import Fraction
from flint import arb,ctx,fmpq,fmpq_mat
from active_kernel import core,dot
ctx.prec=780
z=arb(0); u=arb(1)
N=4
def Q(a,d=1):
    q=Fraction(a)/d
    return arb(fmpq(q.numerator,q.denominator))
class AD:
    def __init__(self,a,D=None):
        self.value=a if isinstance(a,arb)else Q(a)
        self.d=tuple(D)if D is not None else (z,)*N
    @staticmethod
    def promote(x):return x if isinstance(x,AD)else AD(x)
    def __add__(self,y):
        y=self.promote(y);return AD(self.value+y.value,(u+v for u,v in zip(self.d,y.d)))
    __radd__=__add__
    def __neg__(self):return AD(-self.value,(-x for x in self.d))
    def __sub__(self,y):return self+-self.promote(y)
    def __rsub__(self,y):return self.promote(y)+-self
    def __mul__(self,y):
        y=self.promote(y);return AD(self.value*y.value,(a*y.value+self.value*b for a,b in zip(self.d,y.d)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.promote(y);guard(y)
        b=self.value/y.value
        return AD(b,((a-b*v)/y.value for a,v in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.promote(y)/self
    def __pow__(self,n):
        assert n>=0
        return AD(1)if n==0 else AD(self.value**n,(x*n*self.value**(n-1)for x in self.d))
def val(x):return x.value if isinstance(x,AD)else x
def guard(x):assert 0 not in val(x),val(x)
def eq(x,cut='1e-75'):
    x=val(x);assert 0 in x and abs(x)<Q(cut),x
def D(a,d=1):return AD(Q(a,d))
center=[
'0.5434925205996043897980750815211507436528017023383598672396609105031503228987948131159934487458019988616271899824878620920361587485',
'0.063414377162934799042769549333476599771912111490856633806510406063372583139606960123873796146026585647876050835647662473228434835',
'0.1344393506534301383337356313089712159533690274364048469849321898094062986369506731012315602971201572222358404384464846718415238305',
'0.4268823882881935276312288469286886798996993354052080604283274510006284676711109885418295454158842065614447083670832493485082792952',
]
radius=Q('1e-113')
def contract(verbose=True):
    C=list(map(Q,center))
    I=[[u if i==j else z for j in range(N)]for i in range(N)]
    f=lambda X:core([AD(x,h)for x,h in zip(X,I)],D,guard,eq)
    ff,_=f(C)
    FX,K=f([arb(c,radius)for c in C])
    J=fmpq_mat([[x.mid().fmpq()for x in y.d]for y in ff]);R=J.inv()
    RR=[[arb(R[i,j]) for j in range(N)]for i in range(N)]
    e=max(abs(dot(q,[f.value for f in ff],z))for q in RR)
    slopes=[sum((abs(I[i][j]-dot(q,[f.d[j]for f in FX],z))for j in range(N)),z)for i,q in enumerate(RR)]
    assert e<Q('1e-125') and e<radius/4
    assert all(v<Q('1e-80')for v in slopes) and all(0 in f.value for f in FX)
    def vv(x):return [vv(t)for t in x]if isinstance(x,list)else val(x)
    if verbose:print('Four original compatibility gates: rational contraction on 1e-113 box; correction <1e-125 and derivative norm <1e-80')
    K={k:vv(v)for k,v in K.items()}
    assert all(abs(x-y)>Q('.043')for j,x in enumerate(K['T'])for y in K['T'][:j])
    assert all(Q('.021')<abs(x)<Q('2')for x in K['b'])
    assert all(Q(0)<x<Q(1)for x in K['T'][1:-1])
    assert Q('.3')<abs(K['Zread'])
    if verbose:print('Guards on entire box: all scalar gaps >.043, raw masses .021<abs<2, actual pure-old quartic read |Z|>.3')
    return K
if __name__=='__main__':contract()
