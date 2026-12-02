from flint import arb, arb_mat
import sympy as S
from verify import aQ
def gs(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def QH(x):
    return [x**(j+3)/(j+3)-x**(j+2)/(j+2)+x*gs(x)/((j+2)*(j+3)) for j in range(4)]
Xsym = S.symbols("X")
assert gs(Xsym).subs(Xsym,1)==1
for j in range(5):
    assert S.integrate(Xsym*(1-Xsym)*gs(Xsym)*Xsym**j,(Xsym,0,1))==0
# Original guarded F8 contact, not an altered polynomial family.
b = S.symbols("b")
a = (24-45*b+20*b*b)/(30*(1-b)**2)
v = 2*a/b
om = v**3*(3*v*v-15*v+20)/16
P = [S.cancel(a*(a-1)*a**j-om*b*(b-1)*b**j) for j in range(4)]
parts = [S.fraction(f) for f in P]
den = S.lcm_list([d for _,d in parts])
num = [S.cancel(f*den) for f in P]
common = S.gcd_list(num)
assert S.cancel(common-(30*(1-b)**2)**3*a*(a-1)*(a-b)) == 0
assert all(f.degree()==1 and (f.eval(0)==0 or f.eval(1)==0) for f,_ in S.factor_list(S.Poly(den,b))[1])
assert S.gcd(S.Poly(den,b), S.Poly(common,b)).degree()==0
polyC = [S.Poly(S.cancel(f/common),b) for f in num]
assert [f.degree() for f in polyC]==[7,7,8,9]
cc = [[aQ(str(f.nth(j))) for j in range(10)] for f in polyC]

def syl(f,g):
    n,m=len(f)-1,len(g)-1
    def row(F,k):
        return [arb(0)]*k+list(reversed(F))+[arb(0)]*(n+m-k-len(F))
    return arb_mat([row(f,k) for k in range(m)]+[row(g,k) for k in range(n)])
