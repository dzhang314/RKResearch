"""Rigorous four-gate actual interleaved root."""
from fractions import Fraction
from flint import arb,ctx,fmpq,fmpq_mat
from kernel import core,dot
ctx.prec=880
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
def sqrtAD(a):
    assert a.value>0
    q=a.value.sqrt()
    return AD(q,(x/(2*q)for x in a.d))
def val(x):return x.value if isinstance(x,AD)else x
def guard(x):assert 0 not in val(x),val(x)
def eq(x,cut='1e-75'):
    x=val(x);assert 0 in x and abs(x)<Q(cut),x
def D(a,d=1):return AD(Q(a,d))
center=['0.042862260710539440180715533056797930662449499813646776290509343620099299277218281546829051613224850399804988180760569149669524925519923306340709404902072928', '0.13716612797562402166744197242245367866545282760198321655142093260844893297444973080094903921022273270968867494069177662123230572021601325603846960821189402', '0.33155500036829080712893328325449377316856957582485895438072851291415119415089059190195166520301937154509807404807060692296869973335531901219571064085122643', '0.84394663865047625568450064022658918170252009577130147086913082252225553215956705667319645552140749027763661478969286076653247845926454796010864221541491189']
radius=Q('1e-128')
def contract(verbose=True):
    C=list(map(Q,center));I=[[u if i==j else z for j in range(N)]for i in range(N)]
    run=lambda U:core([AD(x,d)for x,d in zip(U,I)],D,sqrtAD,guard,eq)
    f,_=run(C); F,K=run([arb(x,radius)for x in C])
    J=fmpq_mat([[y.mid().fmpq()for y in v.d]for v in f]); R=J.inv()
    RR=[[arb(R[i,j])for j in range(N)]for i in range(N)]
    err=max(abs(dot(v,[y.value for y in f],z))for v in RR)
    rate=[sum((abs(I[i][j]-dot(v,[y.d[j]for y in F],z))
                 for j in range(N)),z)for i,v in enumerate(RR)]
    assert err<Q('1e-151') and err<radius/4
    assert all(x<Q('1e-96')for x in rate) and all(0 in y.value for y in F)
    conv=lambda v:[conv(x)for x in v]if isinstance(v,list)else val(v)
    K={k:conv(v)for k,v in K.items()}
    assert all(abs(x-y)>Q('.017')for i,x in enumerate(K['T'])for y in K['T'][:i])
    assert all(Q(0)<x<Q(1)for i,x in enumerate(K['T'])if i not in (1,9))
    assert all(Q('.013')<abs(x)<Q('3')for x in K['b'])
    assert abs(K['Z'])>Q('.26') and K['disc']>Q('.25')
    npos=sum(x>0 for x in K['b'][6:])
    if verbose:
        print('Actual scalar mass signs, positive then negative:',npos,10-npos)
        print('Original four interleaved gates, exact rational contraction; radius 1e-128, correction <1e-151, norm <1e-96')
        print('All guards: positive discriminant >.25, ten live signed actual scalar masses abs >.013, all gaps >.017, true old1 quartic >.26')
    return K
if __name__=='__main__':contract()
