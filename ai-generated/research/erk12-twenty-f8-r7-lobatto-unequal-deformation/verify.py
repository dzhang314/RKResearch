"""Exact true-word identities for the unequal two-old-row deformation."""
import sympy as S
Q=S.Rational
a,r,s,X=S.symbols('a r s X',real=True)
O=S.Integer(1);Z=S.Integer(0)
A=[[],[a],[Q(1,2)-1/(8*a),1/(8*a)],[-1+1/(2*a),-1/(2*a),2],
   [Q(1,6),0,Q(2,3),Q(1,6)]]
c=S.Matrix([sum(row)for row in A])
act=lambda v:S.Matrix([S.factor(sum(x*y for x,y in zip(b,v)))for b in A])
power=lambda n:c.applyfunc(lambda x:x**n)
C=S.diag(*c)
d=act(c)-power(2)/2; f=act(d)
E=act(power(2))-power(3)/3
eq=lambda x,y:S.simplify(x-y)==S.zeros(x.rows,x.cols)
assert c==S.Matrix([0,a,Q(1,2),1,1])
assert eq(d,S.Matrix([0,-a*a/2,0,0,0]))
assert eq(f,S.Matrix([0,0,-a/16,a/4,0]))
assert eq(C*d,a*d)
gamma=2/(3*a)-2
assert eq(E,2*a*d/3+gamma*f)
U=act(f)+(C-O/2*S.eye(5))*f
V=act(power(3))-power(4)/4-(a*a/2)*d+(C+(4*a*a-1)*S.eye(5))*f/(2*a)
G=(C-O/2*S.eye(5))*(C-S.eye(5))*f
assert eq(U,S.zeros(5,1)) and eq(V,S.zeros(5,1)) and eq(G,S.zeros(5,1))
fif=act(act(act(act(act(S.ones(5,1))))))-power(5)/120
D=S.factor(S.Matrix.hstack(d,f,C*f,fif)[1:,:].det())
assert D!=0 and S.factor(fif[-1])==-Q(1,120)
print('actual first-five through-length-five displacement determinant:',D)
beta=lambda x:-(x+4*a*a-1)/(2*a)
M=S.Matrix([
    [1]*5,list(c),list(power(2)-gamma*d),
    list(f+(r-Q(1,2))*d),
    list(power(3)-beta(r)*d),
])
assert S.factor(M.det())==-a*a*(r-1)/64
x=2*r*r*(2*r-1)/3
y=-r*r*(2*r-1)*(6*r-7)/6
k=r*r*(r-1)*(2*r-1)
j=r*r*(1-r)/a
old=S.Matrix([r-j-x-y-k,j,x,y,k])
assert eq(M*old,S.Matrix([r,r*r/2,r**3/3,0,r**4/4]))
n=X*(X-Q(1,2))*(X-1)
assert S.factor(S.integrate(n,(X,0,r)))==r*r*(r-1)**2/4
u,v=S.symbols('u v')
assert S.factor(S.Matrix([[u,v],[r*u,s*v]]).det()-(s-r)*u*v)==0
print('unique five-row degree-four solve determinant:',S.factor(M.det()))
print('PASS: causal actual word grades, old row, integral and tail collision identities')
