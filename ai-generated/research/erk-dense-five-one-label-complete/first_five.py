"""Actual first-five small gates for the equal one-label branch."""
import sympy as S
Q=S.Rational
a,x,y=S.symbols("a x y")
D=-a*a/2
f1=-a/4
fx=-a*x*x*(3-2*x)/4
coef=(1+(x-1)*(y-1)/(3-2*x))/a
slope=(y-1)/(3-2*x)
F=S.Matrix([[a,1,x,y*y/2],[2*a/3,1,x*x,y**3/3],
            [-coef*D,1,x**3,y**4/4],[-slope*D,f1,fx,0]])
det=S.factor(F.det(method="domain-ge"))
assert S.cancel(det-a*a*x*y*y*(x-1)*(x-y)**2*(y-1)/(8*(2*x-3)))==0
print("raw fifth clean augmented determinant",det)
val=[3*x*(x-1)/a,-x*(3*x-2),1]
assert all(S.cancel(sum(F[i,j]*val[j]for j in range(3)))==0 for i in (0,1))
Lf=S.cancel(f1*val[1]+fx)
f=S.cancel(D*val[0])
assert S.cancel(Lf/f+(x+1)/3)==0
assert S.cancel((val[1]+x**3)/f+2*(x-2)/(3*a))==0
Y=x*(2*x-1)/3
assert S.cancel(coef.subs(y,Y)+2*(x-2)/(3*a)-x*(2-x)/(3*a))==0
r=Q(3,2)
N=S.Matrix([[a,1,r],[2*a/3,1,r*r],[a/2,Q(9,8),r**3]])
assert S.factor(N.det())==3*a/32
g,h=(S.Matrix([[1,r],[1,r*r]]).inv()*S.Matrix([y*y/2,y**3/3])).applyfunc(S.cancel)
assert S.cancel(Q(9,8)*g+r**3*h-y**4/4+y*y*(2*y-3)**2/16)==0
print("actual identical-tap raw fifth walls; singular f_x=0 guarded")
