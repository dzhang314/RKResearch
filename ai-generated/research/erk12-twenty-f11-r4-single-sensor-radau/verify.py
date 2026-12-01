"""Exact forward rooted replay and the guarded Radau/Lobatto sensor incidence."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction as Q
import sympy as S

p=Path(__file__).resolve().parents[1]/'erk12-twenty-rough-five-signed-mixed-lock'/'verify.py'
spec=spec_from_file_location('old_words_and_trees',p)
V=module_from_spec(spec)
spec.loader.exec_module(V)
X=V.X

A=[list(map(Q,r.split()))for r in ('','1/3','0 2/3','1/12 1/3 -1/12',
       '7/4 -9 9/4 6','-3/64 9/8 -9/64 -27/64 -1/64','-65/4 81 9/4 -33 -1 -32')]
b=list(map(Q,'11/120 0 27/40 27/40 1/12 -8/15 1/120'.split()))
tt=V.phi(A)
assert all(V.dot(b,tt(t))==Q(1,V.fac(t))for ts in V.levels for t in ts)
t0=((),)*6
t1=tuple(sorted(((),(),(),((),()))))
assert V.size(t0)==V.size(t1)==7 and Q(7,V.fac(t1))==Q(1,3)
assert Q(1,7)-V.dot(b,tt(t0))==Q(-1,1512)
assert Q(1,V.fac(t1))-V.dot(b,tt(t1))==Q(-1,1890)
assert Q(-1,1890)+Q(1,3*1512)==Q(-1,3240)
c=V.mat(A,[Q(1)]*7)
A.append(b)
reads=[V.ek(0,8),V.ek(7,8),b+[Q(0)],[a*x for a,x in zip(b,c)]+[Q(0)]]
weights=lambda n:[[Q(i==0)for i in range(n)],[Q(1)]*n,
                    [Q(1,i+1)for i in range(n)],[Q(1,i+2)for i in range(n)]]
D3=V.solve(weights(4),reads)
A.append([V.at(V.prim(r),Q(1,2))for r in zip(*D3)])
D4=V.solve(weights(5)+[[Q(1,2)**i for i in range(5)]],
           [r+[Q(0)]for r in reads]+[V.ek(8,9)])
tt=V.phi(A)
def rho(t):
    m=V.size(t)
    q=V.mat(D4,tt(t))+[Q(0)]
    return [Q(m,V.fac(t))*(j==m-1)-v for j,v in enumerate(q)]
assert all(not any(rho(t))for ts in V.levels[:5]for t in ts)
H=[[Q(j)for j in q]for q in ([0,1,-3,2,0,0],[0,1,-7,18,-20,8])]
assert V.rkrows(H)==2 and V.rkrows(H+[rho(t)for t in V.levels[5]])==2
print('All 37 original old B6 reads; literal F9 true through size five; actual U6 rank two and normalized size-seven mean contrast.')

a,b=S.symbols('a b')
J=X*(1-X)
h0=X*(X-1)*(2*X-1)
h1=h0*(2*X-1)**2
P0=J**2/2
P1=J**2/2-4*J**3/3
assert S.expand(S.diff(P0,X)-h0)==0 and S.expand(S.diff(P1,X)-h1)==0
N=X*(X-1)*(X-Q(1,2))*(X-a)*(X-b)
assert S.expand(V.im(N)-(a+b-1)/120)==0
assert S.cancel(P1.subs(X,b)/P0.subs(X,b)-(2*a-1)**2
                -(4*a*(1-a)-S.Rational(8,3)*b*(1-b)))==0
assert S.factor(P1.subs(X,a)/P0.subs(X,a)-P1.subs(X,Q(1,2))/P0.subs(X,Q(1,2)))==\
       S.Rational(2,3)*(2*a-1)**2
print('Compensated literal row pays both grade-six primitives; independent middle/pilot reads; exact quintic mean guard.')

p,y,s,t=S.symbols('p y s t')
rad=S.solve([V.im(X*(X*X-s*X+t)), V.im(X**2*(X*X-s*X+t))],(s,t))
assert rad=={s:S.Rational(6,5),t:S.Rational(3,10)}
G=V.jac(5)
gf=S.Poly(G,X).clear_denoms()[1].as_expr()
R=S.resultant(gf.subs(X,p),10*p*p-12*p*y+3*y*y,p)
assert S.Poly(R,y).degree()==10
assert S.gcd(gf.subs(X,y),R)==1
# Independent explicit rational old R4 word basis (Kutta old3 and its output).
B=[list(map(Q,r.split()))for r in ('','1/2','-1 2','1/6 2/3 1/6')]
c=V.mat(B,[Q(1)]*4)
e=[z-x*x/2 for x,z in zip(c,V.mat(B,c),strict=True)]
assert V.rkrows([[Q(1)]*4,c,[x*x for x in c],e])==4
print('37-read premise and 4-coordinate genuinely quadratic old word basis; exact degree-ten ratio resultant coprime to Lobatto G5.')
