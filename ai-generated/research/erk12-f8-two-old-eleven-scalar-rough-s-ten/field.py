"""Exact degree-four arithmetic and independently checked real place."""
from mesh import Q,X,J,mesh,R
from flint import fmpq_poly,ctx
from sympy import Poly,Rational,Symbol
def quotient(M):
    class K:
        __slots__=('v',)
        def __init__(self,x=0,y=1):
            self.v=x.v if isinstance(x,K) else x%M if isinstance(x,fmpq_poly) else fmpq_poly([Q(x,y)])
        def __add__(self,b):return K(self.v+K(b).v)
        __radd__=__add__
        def __neg__(self):return K(-self.v)
        def __sub__(self,b):return self+-K(b)
        def __rsub__(self,b):return K(b)+-self
        def __mul__(self,b):return K(self.v*K(b).v)
        __rmul__=__mul__
        def __truediv__(self,b):
            g,s,_=K(b).v.xgcd(M)
            assert g==fmpq_poly([1]),(self,b,g)
            return K(self.v*s)
        def __rtruediv__(self,b):return K(b)/self
        def __eq__(self,b):return self.v==K(b).v
        def __bool__(self):return not self.v.is_zero()
        def __pow__(self,p):
            if p<0:return (1/self)**(-p)
            out=K(1);x=self
            while p:
                if p%2:out*=x
                x*=x;p//=2
            return out
        def __repr__(self):return repr(self.v)
    return K

p,s,u,t,r,a,l=map(Q,('.2','.1','.16','.8','.9','.05','.03'))
M,P=mesh(p,s,u,t,r,a,l)
assert P.degree()==2 and P[1]*P[1]>4*P[0]*P[2]
A=M(0)[1][0];B=M(1)[1][0]-A
den=X+B;num=-(X*X+A)
T=P[2]*num*num+P[1]*num*den+P[0]*den*den
T=T/T.leading_coefficient()
proof=Poly.from_list(list(reversed([Rational(str(v))for v in T])),Symbol('w'))
assert T.degree()==4 and proof.is_irreducible
K=quotient(T)
Z,O=K(0),K(1)
lo=K(X); b=(-(lo*lo+K(A)))/(lo+K(B))
assert sum(K(c)*b**i for i,c in enumerate(P))==0
hi=-b-lo
ctx.dps=140
rad=R(P[1]*P[1]-4*P[0]*P[2]).sqrt()
br=(-R(P[1])-rad)/R(2*P[2])
cr=R(A)+R(B)*br
root=(br*br-4*cr).sqrt()
loR,hiR=(-br-root)/2,(-br+root)/2
def E(x):
    s=R(0)
    for q in reversed(list(K(x).v)):s=s*loR+R(q)
    return s
assert R(".46763")<loR<R(".46764") and R(".74118")<hiR<R(".74119")
assert 0 in E(hi)-hiR
assert 0 not in loR+R(B)
print("exact irreducible root quartet and chosen two real nodes isolated:",loR.str(12,radius=False),hiR.str(12,radius=False))
