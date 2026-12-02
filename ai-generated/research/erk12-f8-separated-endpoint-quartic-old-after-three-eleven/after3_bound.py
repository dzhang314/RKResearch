"""Outward exact contraction for the five selected original compatibility gates."""
from fractions import Fraction
from flint import arb,ctx,fmpq,fmpq_mat
from after3_fifth import core,dot
ctx.prec=920
z=arb(0); u=arb(1)
N=5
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
'0.8235746681815541091598541563960674294587760529670023995255231968922839765001016232583984264200394753227586245128347517221732139902719872772666825473515163',
'0.8833860120784446641041536890713867349654478891319745125397790835938948323595282464317718092720633463683166455450728784337109558733350876456901854664681438',
'0.7600069871175636658647968209725028229619191716273190319274882044285444563545665135132838491752527870365220403055512125755855642314445827604786427412785887',
'0.04175261557945780622452539104234643953950923327883794220590615489431173552500088467668533993098096981813561921271222733295708481315119941249420287483987546',
'0.9652272560350713177265874006758639966598979080984585833353787104338869792076160670874644149094940070722579687879793192556385976650264737270648918082737686',
]
radius=Q('1e-136')
def gates(a,k,check=eq,extra=False):
    v,buf=core(a[:4],k,guard,front=(k(1,6),k(1,5),k(3,11),k(-5,16),a[4]),
               info=True,check=check,complete=extra)
    return v+[buf['u0']],buf

def contract(verbose=True):
    C=list(map(Q,center))
    I=[[u if i==j else z for j in range(N)]for i in range(N)]
    def f(X):return gates([AD(x,h)for x,h in zip(X,I)],D)[0]
    ff=f(C)
    box=[arb(c,radius)for c in C]
    FX=f(box)
    J=fmpq_mat([[x.mid().fmpq()for x in y.d]for y in ff])
    R=J.inv()
    RR=[[arb(R[i,j])for j in range(N)]for i in range(N)]
    e=max(abs(dot(q,[f.value for f in ff],z))for q in RR)
    slopes=[sum((abs(I[i][j]-dot(q,[f.d[j]for f in FX],z))for j in range(N)),z)
            for i,q in enumerate(RR)]
    assert e<Q('1e-148') and e<radius/4
    assert all(v<Q('1e-90')for v in slopes) and all(0 in f.value for f in FX)
    if verbose:print('Five original gates: rational contraction on 1e-136 box; correction <1e-148 and derivative norm <1e-90')
    F,K=gates(box,Q)
    c,b,a=K['other'];eq(a-u)
    disc=b*b-4*c
    assert disc>Q('.08')
    oth=[(-b-disc.sqrt())/2,(-b+disc.sqrt())/2]
    assert Q('.181')<oth[0]<Q('.183') and Q('.465')<oth[1]<Q('.467')
    F,K=gates(box,Q,extra=oth)
    for r in F:eq(r)
    T=K['TT'];mass=K['mass']
    assert min(abs(a-b)for i,a in enumerate(T)for b in T[:i])>Q('.016')
    assert all(Q('.028')<abs(x)<Q('14.285')for x in mass)
    assert all(z<x<u for i,x in enumerate(T)if i not in (3,10))
    assert abs(K['Zread'])>Q('.041')
    if verbose:print('All scalar clock gaps >.016, all interior nonendpoint clocks, raw masses .028<abs<14.285; true old quartic |Z|>.041')
    Y=K['YY'];a=K['a'];c=[z,u,z,u]+[t/a for t in T]
    W=[u,u,-u,-u]+mass
    L=[[],[u],[z,z],[u,z,z]]
    for i,x in enumerate(K['L']):
        L.append([Y[i]-sum(x,z),x[0],z,z]+x[1:]+[z]*(i+1-len(x)))
    L.append([u/a]+[z]*13)
    plain=[r[:]for r in L]
    for j in range(8,15):
        t=L[j][7]*W[2]/W[7]
        L[j][2]+=t; L[j][0]-=t
        eq(L[j][2]/W[2]-L[j][7]/W[7])
        eq(L[j][2]+L[j][0]-plain[j][0])
    for i,(r,t) in enumerate(zip(L,c)):
        assert len(r)==i
        eq(sum(r,z)-t)
    # True scalar injection of through-three frame: through-three excesses
    # are aligned multiples of d, d0 fixes the constant multiplier, and d
    # does not agree with a quadratic on these four nonzero physical sites.
    from after3_util import linterp
    ix=(0,1,2,4)
    guard(linterp([Y[i]for i in ix],[K['d']/K['q'][i]for i in ix],Q,guard)[-1])
    K.update(L=L,Y=c,b=W,plain=plain,gamma=K['q'],chi=[row[-1]for row in K['aQ']],qcoeffs=K['cofs'])
    return K
if __name__=='__main__':contract()
