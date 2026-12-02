"""High-precision analytic derivatives. Discovery driver below is not a certificate."""
from gates import core
from flint import arb,ctx,fmpq,fmpq_mat
from fractions import Fraction
import sys
ctx.prec=900
N=6
def Q(x):
    if isinstance(x,arb):return x
    if isinstance(x,Fraction):return arb(fmpq(x.numerator,x.denominator))
    return arb(str(x)) if isinstance(x,float)else arb(x)
class AD:
    __slots__=('value','d')
    def __init__(self,a,D=None):
        self.value=Q(a)
        self.d=tuple(D)if D is not None else (arb(0),)*N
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
    def __eq__(self,x):return self.value==self.promote(x).value
    def __ne__(self,x):return not self.__eq__(x)
    def __bool__(self):return 0 not in self.value
    def __float__(self):return float(self.value)
    def __repr__(self):return repr(self.value)
def sqrtAD(a):
    assert a.value>0
    q=a.value.sqrt()
    return AD(q,(x/(2*q)for x in a.d))
def val(x):return x.value if isinstance(x,AD)else Q(x)
def guard(x):assert 0 not in val(x),val(x)
def EQ(x,rad='1e-25'):
    x=val(x);assert 0 in x and abs(x)<Q(rad),x

CENTRE=(
    '0.7222912895242106657978612625859858255974883994163185002340771764874006501001947461474890799231',
    '0.1433160591452738086945244730498596870752138032453473310087931956420351925292036193574161738166',
    '0.5889406138645362856713076242404220810371507034866523673050292728432721594291373986496528305889',
    '0.1322667744257558747072794477103784702504244128488600694667951824033234561511180165486150331419',
    '0.5826509068584400679666966623047204675113094556927899639139621880851296305855772422103824526306',
    '0.9201312259685836809076461533504943703973046074582093863842465467219500812271194984470086961625',
)
# Exact integers / powers-of-ten; never binary floats.
T_FIXED=Fraction('0.29894533200634665')
R_FIXED=Fraction('1.2835015820054212')
A_FIXED=Fraction(1,2)
RADIUS=Fraction(1,10**66)
ORDER=(0,1,3,2)
def unpack(X,C):
    return [X[0],X[1],C(T_FIXED),C(R_FIXED),*X[2:]]
def contract(verbose=True):
    ctx.prec=900
    C=[Q(Fraction(x))for x in CENTRE]
    I=[[arb(i==j)for i in range(6)]for j in range(6)]
    rad=Q(RADIUS)
    box=[arb(c,rad)for c in C]
    run=lambda xs:core(unpack([AD(v,d)for v,d in zip(xs,I,strict=True)],AD),ORDER,AD(A_FIXED),AD,guard)
    Fc,_=run(C)
    Fb,p=run(box)
    pre=fmpq_mat([[d.mid().fmpq()for d in y.d]for y in Fc]).inv()
    def fmul(i,v):
        return sum((arb(pre[i,j])*x for j,x in enumerate(v)),arb(0))
    def nrm(x):return sum(map(abs,x),arb(0))
    cap=[nrm([I[i][j]-fmul(i,[f.d[j]for f in Fb])for j in range(6)])for i in range(6)]
    imp=[abs(fmul(i,[f.value for f in Fc]))for i in range(6)]
    assert max(cap)<Q(Fraction(1,10**34))
    assert max(imp)<Q(Fraction(1,10**72))
    assert all(x+rad*y<rad for x,y in zip(imp,cap,strict=True))
    assert all(0 in x.value for x in Fb)
    q=lambda s:Q(Fraction(s))
    v=lambda x:x.value if isinstance(x,AD) else Q(x)
    for i,t in enumerate(p['T']):
        for s in p['T'][:i]:
            assert abs(v(t-s))>q('.0069')
        assert abs(v(t)-Q(A_FIXED))>q('.07')
    assert min(abs(v(g))for g in p['gamma'])>q('.069')
    assert min(abs(v(g))for g in p['mass'])>q('.0028')
    assert abs(v(p['rank']))>q('.0000028')
    assert abs(v(p['rw']))>q('.93')
    assert abs(v(p['Pmu']))>q('.0008')
    assert abs(v(p['ratio_difference']))>q('.015')
    for t in p['T'][1:-1]:
        assert v(t)>=0 and v(t)<1
    nm=sum(v(w)<0 for w in p['mass'])
    assert nm==3, nm
    if verbose:
        print('Exact rational preconditioner, all six original root equations: contraction in radius 1e-66')
        print('Centre correction < 1e-72, derivative infinity norm < 1e-34')
        print('Actual physical clock gap > .0069, off-mesh a clearance > .07, all eleven masses > .0028 in magnitude')
        print('Original seventh-input minor > 2.8e-6 in magnitude, last-column guard > .93, ratio gap > .015')
        print('Signed scalar rule: 3 negative and 8 positive weights')
    return box

if __name__=='__main__':contract()
