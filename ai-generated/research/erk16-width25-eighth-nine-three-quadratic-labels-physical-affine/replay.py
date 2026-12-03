"""Exact coefficient checks in Q[a,z,rho] for the last two original seed sites."""
from collections import defaultdict
from fractions import Fraction as F
class P(dict):
    def __init__(self,data=0):
        if isinstance(data,(F,int)): data={(0,0,0):F(data)}
        super().__init__({e:F(c) for e,c in data.items() if c})
    def __add__(self,r):
        a=defaultdict(F,self)
        for k,c in P(r).items(): a[k]+=c
        return P(a)
    __radd__=__add__
    def __neg__(self): return P({e:-c for e,c in self.items()})
    def __sub__(self,r): return self+(-P(r))
    def __rsub__(self,r): return P(r)+(-self)
    def __mul__(self,r):
        a=defaultdict(F)
        for e,c in self.items():
            for f,v in P(r).items(): a[tuple(i+j for i,j in zip(e,f))]+=c*v
        return P(a)
    __rmul__=__mul__
    def sub(self,i,x):
        vals=[a,z,rho]; vals[i]=P(x); res=P()
        for e,c in self.items():
            term=P(c)
            for v,n in zip(vals,e):
                for _ in range(n): term=term*v
            res+=term
        return res
a,z,rho=(P({tuple(int(i==j) for i in range(3)):1}) for j in range(3))
# g = a * z**2 * b_last2/d_last2, via the quadratic primitive.
g=-a-2*rho*(z-a)
# a * e_last2/d_last2, via the cubic primitive and this g.
e_at_z=-3*a*rho*(z-a)-z*g
a_eta=a-3*a*rho+2*rho*z
assert e_at_z==a*a+(z-a)*a_eta
assert g.sub(1,0)==a*(2*rho-1)
# 3N(Y^2 b+d)-Y(Y^2 b+d) at a general input clock x=z',
# equals ((eta+3rho-1)(x-a))*d.  This coefficient is 2rho*z/a.
assert a_eta+3*a*rho-a==2*rho*z
# 2N(Yb+d/a)-Y(Yb+d/a)=(2rho-1)(Y-a)d/a.
assert a+2*rho*(z-a)-z==(2*rho-1)*(z-a)
print("Two-finisher elimination, zero-second-clock gate, and both homogeneous-recurrence coefficients: exact.")
