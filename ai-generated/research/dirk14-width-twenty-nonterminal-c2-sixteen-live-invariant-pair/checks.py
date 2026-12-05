import sympy as S
from fractions import Fraction as Q
from math import prod
from itertools import product
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,t=S.symbols('x t')
K=S.QQ.frac_field(t)
def poly(f): return S.Poly(f,x,domain=K)
def L(f):
    return poly(sum(c*x**i/(i+2) for (i,),c in f.terms()))
X=poly(x)
V=poly(x**3-x**2+t*x-t**2/(9*(1-2*t)))
d=t/(12*t-3)
V4=V*poly(x-d)
F0=L(V)
W4=X**2*F0-X*V4.mul_ground(Q(1,5))
assert W4.degree()<=4 and W4.nth(0)==0
P1=poly((90*t*x+t-30*x)/(9*(16*t-5))-d)
assert (P1*F0-L(V4))%V==poly(0)
sigma=t*(22*t-7)/(15*(3*t-1)*(4*t-1))
assert S.cancel(P1.eval(sigma))==0 and P1.degree()==1
Y=L((W4*P1).exquo(X))
if mode=='standard':
    P2=(Y*F0.invert(V))%V
else:
    # Independent solve: coefficient matrix for multiplication by F0 in Q(t)[X]/V.
    cols=[(F0*X**i)%V for i in range(3)]
    M=S.Matrix([[f.nth(j) for f in cols] for j in range(3)])
    y=S.Matrix([(Y%V).nth(j) for j in range(3)])
    c=M.inv()*y
    P2=poly(sum(c[i]*x**i for i in range(3)))
assert (P2*F0-Y)%V==poly(0) and P2.degree()<=2
expected=-t**2*(7*t-2)**2/(135*(3*t-1)*(4*t-1)**2*(10*t-3))
assert S.cancel(P2.eval(sigma)-expected)==0
guard=t*(2*t-1)*(3*t-1)*(4*t-1)*(10*t-3)*(16*t-5)
for f in list(P1.all_coeffs())+list(P2.all_coeffs())+[sigma,d,expected,guard]+list(V.all_coeffs()):
    den=S.fraction(S.cancel(f))[1]
    assert S.rem(guard**8,den,t)==0
assert d.subs(t,Q(2,7))==sigma.subs(t,Q(2,7))==Q(2,3)
print('Exact zero-base residual: P2(sigma) = -t^2(7t-2)^2/[135(3t-1)(4t-1)^2(10t-3)]')
print('Inherited guards cover all denominators; t=2/7 forces residual and fourth clock both 2/3.')
xs=list(map(Q,range(16)))
mu=[1/prod(xi-xj for xj in xs if xj!=xi) for xi in xs]
assert all(sum(m*z**k for m,z in zip(mu,xs))==int(k==15) for k in range(16))
for h,dg in product((7,8),range(4)):
    if max(h,5+dg)!=8: continue
    for j in range(7,12):
        i=max(0,min(j-h,j-5-dg)+1)
        assert i==j-7 and j+1+j-4-i==j+4
    assert 2*h<=16 and dg+13<=16
    assert 2*dg+3+5<=14
    if h==7:
        assert dg==3 and 2*dg+2+h-1==14
print('Singleton rational ranks, degree-15 barycentric moment and moving-hull budgets: exact.')
