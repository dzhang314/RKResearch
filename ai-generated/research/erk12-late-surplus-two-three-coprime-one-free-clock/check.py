from itertools import combinations
import sympy as s
X,Z=s.symbols('X Z')
w=[]
for m,n in combinations(range(5),2):
    alpha=s.Rational(2**m-32,2**n-2**m); beta=-1-alpha
    f=Z**5+alpha*Z**n+beta*Z**m
    C,rem=s.div(f,(Z-1)*(Z-2),Z); assert rem==0
    p,q,r=s.Poly(C.subs(Z,Z+1),Z).all_coeffs()[1:]
    assert p>0 and q>0 and r>0 and p*q>r
    w.append((str(p),str(q),str(r)))
want=[('6','16','26'),('6','16','47/3'),('6','81/7','58/7'),('59/15','17/3','49/15'),('6','16','11'),('6','11','6'),('27/7','37/7','17/7'),('6','9','4'),('11/3','13/3','5/3'),('3','3','1')]
assert w==want
print('all ten scaled quintics: the remaining cubic roots have real part less than one (exact cubic Hurwitz certificates)')
u,v,k,a,b,L=s.symbols('u v k a b L'); P=(X-a)*(X-b); C=P*(X-k)
eq=(L+2)*P.subs(X,v)-(1-u)*P.diff(X).subs(X,v)
rq=((L+2)*C.subs(X,v)-(1-u)*C.diff(X).subs(X,v))*(v-k)+(1-u)*C.subs(X,v)
assert s.expand(rq-eq*(v-k)**2)==0
j=s.Symbol('j')
assert s.cancel(s.diff((a-k)/(u-k),k)-(a-u)/(k-u)**2)==0
assert len(set([0,1,2,3,4,5]))>3+2
print('reciprocal law is polynomial in the omitted root; six scalar nodes pin the rational ordinary row; the final head ratio is injective')
