from sympy import Rational as Q, factor, symbols
A,B,C,D,t=symbols("A B C D tau")
def eq(a,b=0):assert factor(a-b)==0,(a,b)
ub,ud=symbols("u_b u_d")
Tb=[A,B,C,D];QQ=lambda y: (y-A)*(y-B)*(y-C)*(y-D)
qprime=lambda y:factor(QQ(t).diff(t).subs(t,y))
ed=-D*D*ud/2
eb=ed*qprime(D)/qprime(B)
rb=2*D/3+D*(D-B)/(3*(D-C))
original=B**2*(3*D-2*B)*ub/6+(D-rb)*eb
rhs=B**2*(A-B)*(3*D-2*B)*ub+D**3*(A-D)*ud
eq(6*(A-B)*original,rhs)
print("zero helper in third chronological slot: original two live weighted comparisons imply the same gate")
