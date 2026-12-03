from sympy import Matrix, Rational as Q, expand, factor, integrate, symbols
X,E,A,u,q=symbols("X E A u q")
def eq(a,b=0):assert factor(a-b)==0,(a,b)
T=1-X
K=sum(v*X**(i+1)for i,v in enumerate(symbols("k0:4")))+X**5
R=(X-1)*K
I=lambda p:integrate(expand(p),(X,0,1))
for j in range(4):
    eq(I(T*X**j*R),-I(T**2*X**j*K))
    eq(I(T*X**j*R)-I(T*X**(j+1)*R),-I(T**3*X**j*K))
print("exact h=1 replacements at both dark zero-moment exits")
tau=-Q(1,2)
n0,n1,n2=0,q,(3*u-1)*q
eq((n0-n1)/2-tau*(n1-A*n0))
eq((n0+n1-2*n2)/6-tau*(n2-A*n1),(u-A)*q/2)
print("independent original two reflected minus-one-fourth rows preserve a=u exclusion")
eq(Matrix([[E*q/3,E**2*q/4],[E**2*q/4,E**3*q/5]]).det(),E**4*q*q/240)
eq(Matrix([[q/2,E*q/3],[E*q/3,E**2*q/4]]).det(),E**2*q*q/72)
print("both actual non-dark R receiver tails are nongeometric before Jacobi forcing")
