"""Exact replay only: core similarity, two real entrances, and movable exclusion.
Run beside the frozen sibling ERK11 witness, or pass that witness's directory.
"""
from fractions import Fraction as F
from pathlib import Path
from math import factorial, prod
from sys import argv
import hashlib
import importlib.util
import sys
import sympy as S
from sympy.polys.domains import QQ, AlgebraicField
from sympy.polys.rings import ring

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
old = Path(argv[1]).resolve() if len(argv) > 1 else here.parent / 'erk11-seventeen-double-real'
for digest, name in [s.split() for s in (here / 'upstream.sha256').read_text().splitlines()]:
    assert hashlib.sha256((old / name).read_bytes()).hexdigest() == digest
sys.path.insert(0,str(old))
from head_release import A, A2, R, R2, J2, S as sizes, T, w as wf, O, Z, D, E, dot, pnew, sol, N6
sys.path.pop(0)

# The second literal release: A' = M A2 M^{-1} on the already released head.
K = wf.field
AA = [row + [Z]*(7-len(row)) for row in A2]
M = [[O if i==j else Z for j in range(7)] for i in range(7)]
Mi = [row.copy() for row in M]
M[4][3],M[4][4] = 2*O/3,O/3
Mi[4][3],Mi[4][4] = -2*O,3*O
mm = lambda X,Y: [[sum((X[i][k]*Y[k][j] for k in range(len(Y))),Z) for j in range(len(Y[0]))] for i in range(len(X))]
assert mm(M,Mi) == [[O if i==j else Z for j in range(7)] for i in range(7)]
A3 = mm(mm(M,AA),Mi)
assert all(not A3[i][j] for i in range(7) for j in range(i,7))
assert A3[4] == [(2*x+y)/3 for x,y in zip(AA[3],AA[4])]
c = [sum(row,Z) for row in A3]
Lpoly = [Z,Z,5*wf/4,-5*(3*wf+2)/12,5*(wf+3)/16,-O/4]
evalf = lambda p,x: sum((a*x**i for i,a in enumerate(p)),Z)
assert evalf(Lpoly,2*O)==O/3
J3a, R3a = [],[]
for i,(t,k) in enumerate(zip(T[:sizes.index(8)],sizes)):
    a = [prod((J3a[j][s] for j in t),start=O) for s in range(7)]
    R3a.append(a);J3a.append([k*dot(row,a) for row in A3])
    if k <= 6:
        assert a == [dot(row,R2[i]) for row in M]
        err=dot(E,D[i]) if k==6 else Z
        assert a[4]-c[4]**(k-1)==err/3
        assert a[6]-c[6]**(k-1)==evalf(Lpoly,wf)*err
assert dot(E,D[36])==-96*O
# The next square must not be regarded as a linear similarity.
i = T.index((3,3)); assert sizes[i]==7
squared_old = (2*J2[3][3]**2+J2[3][4]**2)/3
assert (J2[3][3],J2[3][4])==(12*O,Z)
assert R3a[i][4]-squared_old==-32*O

# Physical rough coordinates, and the actual augmented low primitive solve.
rough = [1,2,3,5]
ids = [3,7,11,20]
assert all(not dot(E,D[i]) for i in ids)
w,h,X,s = S.symbols('w h X s')
rough_det = S.factor(S.Matrix([[(R3a[i][j]-c[j]**(sizes[i]-1)).as_expr() for j in rough] for i in ids]).det(method='domain-ge'))
assert rough_det == 16*w**2*(w-2)**2*(w-1)/9
sub = [0,1,3,7,16,11,2,5]
d = lambda i: dot(E,D[T.index((i,))])/5 if sizes[i]==5 else Z
aug_det = S.factor(S.Matrix([[a.as_expr() for a in R3a[i]]+[d(i).as_expr()] for i in sub]).det(method='domain-ge'))
assert aug_det == 256*w**3*(w-2)**3*(w-1)/15
minor = S.factor(S.Matrix([[a.as_expr() for a in R3a[i]]+[s**(sizes[i]-1)] for i in sub]).det(method='domain-ge'))
assert minor == 64*s*w**3*(s-2)*(s-1)*(s-w)*(w-2)**3*(w-1)/3
B = [[sum((Mi[j][i]*pnew[j][k] for j in range(7)),Z) for k in range(5)] for i in range(7)]
for i in range(sizes.index(6)):
    for j in range(5):
        assert dot(R3a[i],[row[j] for row in B])-d(i)*sol[7][j] == (O/sizes[i] if sizes[i]==j+1 else Z)
print('literal double release, supported fourth rough direction, unique primitive solve, and first nonlinear similarity failure OK')

# The signed moments in ordinary polynomial coefficients.
J4= X**4-2*X**3+S.Rational(4,3)*X**2-X/3+S.Rational(1,42)
J3= (2*X-1)*(7*X**2-7*X+1)/14
mom = lambda a,m=1 : S.factor(sum(c*S.Rational(factorial(i),factorial(i+m+1)) for (i,),c in S.Poly(a,X).terms()))
assert all(not mom(X**(1+i)*J4) for i in range(4))
assert all(not mom(X**(1+i)*J3) for i in range(3))
assert S.gcd(S.Poly(J4,X),S.Poly(J3,X)).degree()==0
assert S.Matrix(4,4,lambda i,j:mom(X**(1+i+j))).det()>0
def L(s,a):
    if isinstance(s,int):s=S.Integer(s)
    return 5*a*s**2/4-5*(3*a+2)*s**3/12+5*(a+3)*s**4/16-s**5/4
assert S.factor(L(2,w))==S.Rational(1,3)
assert S.factor(L(w,w))== w**3*(3*w*w-15*w+20)/48

# Verify the two noncolliding real entrances at z=1/3 by strict interval signs.
class I:
    def __init__(self,a,b=None):
        self.a=F(a);self.b=F(a if b is None else b);assert self.a<=self.b
    def __add__(a,b):
        b=b if isinstance(b,I) else I(b);return I(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a): return I(-a.b,-a.a)
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return b+-a
    def __mul__(a,b):
        b=b if isinstance(b,I) else I(b);p=[a.a*b.a,a.a*b.b,a.b*b.a,a.b*b.b];return I(min(p),max(p))
    __rmul__=__mul__
    def __pow__(a,k): return prod([a]*k,start=I(1))
    def __truediv__(a,b):
        b=b if isinstance(b,I) else I(b);assert b.a*b.b>0;return a*I(1/b.b,1/b.a)
    def __rtruediv__(a,b): return I(b)/a
    def sgn(a): return 1 if a.a>0 else -1 if a.b<0 else 0

def ivpoly(coeffs,x):
    v=I(0)
    for c in coeffs:v=v*x+c
    return v
z=F(1,3)
A4w=81*w**4-918*w**3+3420*w**2-5040*w+2240
P5=X*J4
assert P5.subs(X,S.Rational(1,3))==-S.Rational(1,3402)
E=2*S.Rational(1,3)/w
assert S.cancel(P5.subs(X,S.Rational(1,3))-3*L(w,w)*P5.subs(X,E)+(w-2)*(w-1)*A4w/(27216*w*w)) == 0
W=I('0.7670657677356','0.7670657677357');wc=[int(c) for c in S.Poly(A4w,w).all_coeffs()]
assert ivpoly(wc,I(W.a)).sgn()*ivpoly(wc,I(W.b)).sgn()==-1
assert not (ivpoly([int(c) for c in S.Poly(S.diff(A4w,w),w).all_coeffs()],W).sgn()==0)
EI=2*z/W;hi=z/W
assert F(86,100)<EI.a<EI.b<F(88,100)
g=L(W,W)/(-F(1,3402))
P5c=[F(str(c)) for c in S.Poly(P5,X).all_coeffs()]
for lo,up in [('0.1299319063','0.1299319064'),('0.6652306463','0.6652306464')]:
    fn=lambda r:g*ivpoly(P5c,I(r))-L(I(r)/hi,W)
    assert fn(lo).sgn()*fn(up).sgn()==-1
    R=I(lo,up)
    q=[I(1),-(EI+z+R),EI*z+EI*R+z*R,-EI*z*R,I(0)]
    M=[sum(c*F(factorial(i+j),factorial(i+j+2)) for i,c in enumerate(reversed(q))) for j in range(4)]
    print('anchored r interval',lo,up,'Hankel signs',(M[0]*M[2]-M[1]**2).sgn(),(M[0]*M[3]-M[1]*M[2]).sgn())
    assert (M[0]*M[2]-M[1]**2).sgn() == (M[0]*M[3]-M[1]*M[2]).sgn() !=0

# Both moving low constraints. The factors removed here are physical guards.
e,zx=2*h,w*h
cal0=P5.subs(X,zx)-3*L(w,w)*P5.subs(X,e)
jac0=J4.subs(X,e)*J3.subs(X,zx)-J4.subs(X,zx)*J3.subs(X,e)
primitive=lambda p:S.Poly(S.cancel(p).as_numer_denom()[0],w,h).primitive()[1].as_expr()
cal=primitive(cal0/(h*w*(w-2))); jac=primitive(jac0/(h*(w-2)))
Q4=672*h**4-672*h**3+224*h**2-28*h+1
P=1416167424*h**12-3953467392*h**11+4960098304*h**10-3693906944*h**9+1816571904*h**8-620832352*h**7+151084640*h**6-26375720*h**5+3281152*h**4-284382*h**3+16380*h**2-567*h+9
assert S.expand(Q4-42*J4.subs(X,e))==0
assert S.factor(S.resultant(cal,jac,w))==S.factor(375*Q4**3*P)
assert S.Poly(P,h).primitive()[0] == 1
# Rabin's degree-12 criterion, using only the two prime divisors 2 and 3.
f31=S.Poly(P,h,modulus=31).monic(); x31=S.Poly(h,h,modulus=31); assert f31.degree()==12
powers=[x31]
for i in range(12):powers.append((powers[-1]**31)%f31)
assert powers[12]==x31
assert S.gcd(powers[4]-x31,f31).is_one and S.gcd(powers[6]-x31,f31).is_one
assert S.Poly(P,h).is_irreducible

# W is determined uniquely over the whole coefficient field, not just a real sample.
K=AlgebraicField(QQ,(P,h)); WR,W=ring('W',K)
def lift(f):
    return sum((W**i*K([QQ.convert(c) for c in S.Poly(v,h).all_coeffs()]) for (i,),v in S.Poly(f,w).terms()),WR.zero)

def bez(a,b):
    R=a.ring;r,s=a,b;u,v=R.one,R.zero;U,V=R.zero,R.one
    while s:
        q,t=r.div(s);r,s=s,t;u,U=U,u-q*U;v,V=V,v-q*V
    lc=r.LC; r,u,v=r/lc,u/lc,v/lc
    assert u*a+v*b==r and not a.div(r)[1] and not b.div(r)[1]
    return r
wlc=bez(lift(cal),lift(jac)); assert wlc.degree()==1
ww=-wlc[(0,)];hh=K.unit
assert ww.to_list()==[QQ(a,b) for a,b in [(-365213843456,65),(2637356130304,195),(-639311783936,45),(4981248090112,585),(-621561747968,195),(445851208544,585),(-65652820912,585),(4982857432,585),(14078848,585),(-12473132,195),(200312,39),(-9291,65)]]
A,R=ring('R',K)
a4=R**4-2*R**3+K(QQ(4,3))*R**2-K(QQ(1,3))*R+K(QQ(1,42))
a3=(2*R-1)*(7*R**2-7*R+1)/14
E,Z=2*hh,ww*hh
j4=a4.evaluate([(R,E)]);j3=a3.evaluate([(R,E)]);assert bool(hh) and bool(E) and bool(j4) and bool(j3)
F=R*a4/(3*E*j4)-L(R/hh,ww);J=a4*j3-a3*j4
Fa,Fr=F.div(R*(R-E)*(R-Z));Ja,Jr=J.div((R-E)*(R-Z))
assert not Fr and not Jr and Fa.degree()==Ja.degree()==2
assert bez(Fa,Ja)==A.one
D=Fa.resultant(Ja);assert bool(D)
print('moving chart: resultant h-degree 12, irreducible mod 31; unique w; two exact quadratic cofactors have Bezout 1')
