"""Outward contraction on the two original χ conditions."""
from scalar import *
from flint import fmpq_mat
u=o
N=2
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
        y=self.promote(y);guard(y.value)
        b=self.value/y.value
        return AD(b,((a-b*v)/y.value for a,v in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.promote(y)/self
    def __pow__(self,n):
        assert n>=0
        return AD(1)if n==0 else AD(self.value**n,(x*n*self.value**(n-1)for x in self.d))

def D(n,d=1):return AD(Q(n,d))
center=['1.294627899466144399713125410222130516897264712440154475372845936432158638006622015488530797381491485965774000800654181603667048663228747801450872629481909392827613130656617999', '-0.1393073596961436889813983394032865894406818479622331421722266158580493127806339542567855649798495120398589219183513566792833655089543541381915173608021360461451687689875944051']
radius=Q('1e-145')
def observ(K,x,y,A):
    on=A(1)
    a=[x,y,on]
    om=y**3*(6*y*y-15*x*y+10*x*x)/x**5
    nu=(30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5
    mul=[on,om,nu]
    w=[x/(m*prod((x-y for j,y in enumerate(a)if j!=i),start=on))for i,(x,m)in enumerate(zip(a,mul))]
    def read(p):
        p=[A(t)for t in p]
        return sum((c*ev(p,on-X,A(0))for X,c in zip(a,w)),A(0))
    return [read(p)for p in K['obs']],read(K['den'])*A(K['den_scale'])

def contract():
    K=data()
    c=list(map(Q,center))
    I=[[u if i==j else z for j in range(N)]for i in range(N)]
    def run(x):
        v=[AD(t,d)for t,d in zip(x,I)]
        # Pass the exact nth-scalar coordinate intervals, not floating parameters.
        return observ(K,*v,AD)
    f,_=run(c)
    FF,d=run([arb(t,radius)for t in c]);guard(d.value)
    J=fmpq_mat([[x.mid().fmpq()for x in p.d]for p in f]);R=J.inv()
    U=[[arb(R[i,j])for j in range(N)]for i in range(N)]
    e=max(abs(dot(v,[p.value for p in f],z))for v in U)
    slopes=[sum((abs(I[i][j]-dot(v,[p.d[j]for p in FF],z))for j in range(N)),z)
            for i,v in enumerate(U)]
    assert e<Q('1e-166') and e<radius/4
    assert all(v<Q('1e-125')for v in slopes) and all(0 in p.value for p in FF)
    K['x'],K['y']=[arb(t,radius)for t in c]
    print('Two actual moving-front χ equations: exact rational contraction, radius 1e-145; correction <1e-166, norm <1e-125')
    return K
if __name__=='__main__':contract()
