"""Outward Arb contraction for a fixed exact rational y and the five causal gates."""
from flint import arb, fmpq, fmpq_mat, ctx
from gates_exact import Q, setup, trim, J, ev, e0, x0
ctx.prec=750
N=5
Y=Q(25,32)
INIT=[
'0.0195853697953149150666967841762887564813609044466855793565358082915382448477794180807737669956581949133914530532623',
'0.4089893010011894943287795741780932478566157979896505410084958713682650757235139817472787550931254781250090058653834',
'1.084607920558673799883861245827990247815727710923261491021963934575678535033837386626299188008705130831130130261574',
'0.3356475406247929205711863682385658811205956960116755928447233659500715679026047920049489829261033298852629328225376',
'0.9660925861946660196154770898818287135520369697544904531715285053320581760393318015953948772486021625219082356297933']
P2=2**319
CENTER=[fmpq(round(P2*Q(z)),P2)for z in INIT]
RADIUS=fmpq(1,2**180)

def C(z=0):
    if isinstance(z,Q):z=fmpq(z.numerator,z.denominator)
    return arb(z)
def point(x):return float(x.mid())
def sign(x):return 1 if x>0 else (-1 if x<0 else 0)
def nz(x):
    assert sign(x),x
    return x

class D:
    __slots__=('v','g')
    def __init__(self,v,d=None):
        self.v=C(v)
        self.g=tuple(C(z)for z in (d if d is not None else (0,)*N))
    def __add__(r,s):
        if isinstance(s,D):return D(r.v+s.v,[a+b for a,b in zip(r.g,s.g,strict=True)])
        return D(r.v+C(s),r.g)
    __radd__=__add__
    def __neg__(r):return D(-r.v,[-z for z in r.g])
    def __sub__(r,s):return r+-s
    def __rsub__(r,s):return -r+s
    def __mul__(r,s):
        if isinstance(s,D):
            return D(r.v*s.v,[a*s.v+r.v*b for a,b in zip(r.g,s.g,strict=True)])
        v=C(s)
        return D(r.v*v,[a*v for a in r.g])
    __rmul__=__mul__
    def __truediv__(r,s):
        if isinstance(s,D):
            nz(s.v);w=r.v/s.v
            return D(w,[(a-w*b)/s.v for a,b in zip(r.g,s.g,strict=True)])
        v=nz(C(s))
        return D(r.v/v,[a/v for a in r.g])
    def __rtruediv__(r,s):return D(s)/r

def dg(x):
    ph=[D(z,[int(k==j)for j in range(N)])for k,z in enumerate(x)]
    return setup(D(Y),ph,D,lambda z:abs(point(z.v)))

def audit():
    cc=list(map(C,CENTER)); box=[arb(x,C(RADIUS))for x in cc]
    u=dg(cc);v=dg(box)
    JJ=fmpq_mat([[z.mid().fmpq()for z in r.g]for r in u])
    assert JJ.det()
    BB=JJ.inv(); B=[[C(BB[i,j])for j in range(N)]for i in range(N)]
    res=[sum(z*f.v for z,f in zip(r,u,strict=True))for r in B]
    M=[[C(int(i==j))-sum(z*f.g[j]for z,f in zip(r,v,strict=True))
             for j in range(N)]for i,r in enumerate(B)]
    dis=max(abs(z).abs_upper()for z in res)/C(RADIUS)
    gain=max(sum(abs(z).abs_upper()for z in r)for r in M)
    assert dis<C(Q(1,2**100)) and gain<C(Q(1,2**100)) and dis+gain<1
    D0=setup(C(Y),box,C,lambda z:abs(point(z)),extended=8)
    assert all(sign(v)for v in D0['guards'])
    j4=trim(list(map(C,J)),C(e0))
    assert all(sign(ev(j4,a))for a in [C(x0),D0['y'],D0['d'],*D0['layout']])
    for a,b in [(848,850),(2655,2657),(7344,7345),(9150,9152)]:
        assert sign(ev(j4,C(Q(a,10000))))*sign(ev(j4,C(Q(b,10000))))==-1
    assert all(v.contains(0)for v in D0['res'])
    print('Exact 5×5 real contraction. displacement/radius and derivative gain at most',
          float(dis),float(gain),flush=True)
    return D0

if __name__=='__main__':audit()
