import sympy as s
from itertools import combinations
X,p,r=s.symbols('X p rho')
D=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
Dp=s.diff(D(p),p)
Q=X**2/s.Integer(5)-p*X/s.Integer(2)+p**2/s.Integer(3)
f=X**2*(X-p)**2
J=X**3*Q
assert s.expand(s.diff(J,X)-f)==0
assert s.simplify(J.subs(X,p)-p**5/30)==0
U=D(p)+(Dp+2*D(p)/p)*(X-p)+(r+D(p)+p*Dp)*(X-p)**2/p**2
assert s.simplify(U.subs(X,0)-r)==0
assert s.simplify(U.subs(X,p)-D(p))==0
assert s.simplify(s.diff(U,X).subs(X,p)-Dp-2*D(p)/p)==0
W,rem=s.div(s.expand(U*X*Q-p**3*D(X)/30),(X-p)**2,X)
assert s.simplify(rem)==0 and s.degree(W,X)<=3
assert s.simplify(W.subs(X,0)-p/30)==0
assert s.simplify(s.diff(W,r)-X*Q/p**2)==0
assert s.factor(s.discriminant(Q,X))==-p**2/60
print('fresh hidden-endpoint cubic exact; rho slope X Q2/p^2, quadratic discriminant -p^2/60')

r3,beta,tau,sigma=s.symbols('r3 beta tau sigma')
det=s.det(s.Matrix([[r3*tau,132*tau],[132*tau,132**2*beta]]))
assert s.expand(det-132*tau*sigma-132**2*tau*(r3*beta-tau-sigma/132))==0
print('uniform pure-quotient determinant from Laurent identity is 132 tau sigma')

n=0
for j in range(1,3):
    for k in range(j+3,6):
        for path in combinations(range(j,k+1),4):
            edges=set(zip(path,path[1:]))
            assert (j,j+1) in edges or (k-1,k) in edges
            n+=1
assert n==7
print('all seven possible three-step paths between extreme supports hit an endpoint subdiagonal')
