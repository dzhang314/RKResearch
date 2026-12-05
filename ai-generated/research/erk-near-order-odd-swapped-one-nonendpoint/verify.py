import sympy as s
h=s.symbols('h',integer=True,positive=True)
p=2*h+3
a,b,v,Lv,La,Lb=s.symbols('a b v Lv La Lb')
S0=Lv+La+Lb
S1=(a-v)*La+(b-v)*Lb
D2=(b-a)*(b-v)*Lb
assert s.factor(D2-(b-v)*(S1-(a-v)*(S0-Lv)))==0
assert s.simplify(s.factorial(h)*(h+1-p*((h+2)/p)))==-s.factorial(h)
a=(h+1)/p
assert s.simplify(s.Rational(1,2)-a-1/(2*p))==0
assert s.simplify(p/(h+1)-1/(1-a)-p/((h+1)*(h+2)))==0
# Anti-triangular Hankel and its rank-increasing last row for representative sizes.
lam,k=s.symbols('lambda k',nonzero=True)
for n in range(1,11):
 H=s.Matrix(n+1,n+1,lambda i,j:-lam if i+j<n else 0)
 z=s.zeros(n+1,1); z[n,0]=k
 G=H.row_join(z).col_join(z.T.row_join(s.zeros(1,1)))
 assert s.factor(H[:n,:n].det())==(-1)**(n*(n-1)//2)*(-lam)**n
 assert s.factor(G.det())==s.factor(-k*k*H[:n,:n].det())
print('Swapped shifted mask, nonzero rescaled moments and augmented Hankel determinants verified')
