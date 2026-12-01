"""Exact chronological repeated-unequal single-label ingress checks."""
import sympy as S
Q=S.Rational
j,z,y=S.symbols('j z y')
D0,D=-Q(1,2),j-Q(1,2)
M=S.Matrix([[D0,D0**2],[D,D**2]])
assert S.factor(M.det())==-j*(2*j-1)/4
solve=lambda p:(M.inv()*S.Matrix(p)).applyfunc(S.cancel)
E1,E2=solve([-Q(1,3),j-Q(1,3)])
F1,F2=solve([0,-j/2])
assert S.cancel((E1-1)*z+E2*z*z-Q(1,6)-(2*z+1)*(-2*j+2*z+1)/(6*(2*j-1)))==0
r=Q(3,2)
x=Q(9,8)-Q(9,16)/j
v=Q(9,16)/j
assert S.cancel(x+v-r*r/2)==0 and S.cancel(x+v-r**3/3)==0
assert S.cancel(D0*x+D*v)==0
g=S.cancel(D0**2*x+D**2*v)
assert S.cancel(g-Q(9,16)*D)==0
gam=S.cancel((x+v-r**4/4)/g)
assert S.cancel(gam+1/(4*D))==0
H1,H2=solve([-Q(1,4),j-Q(1,4)-gam*j/4])
E,F,H=[a*z+b*z*z for a,b in [(E1,E2),(F1,F2),(H1,H2)]]
N=S.Matrix([[1,r],[1,r*r]])
A,B=(N.inv()*S.Matrix([y*y/2,y**3/3])).applyfunc(S.cancel)
assert S.cancel(Q(9,8)*A+r**3*B-y**4/4+y*y*(2*y-3)**2/16)==0
print('actual clean physical row-five gate: -y^2 (2y-3)^2 / 16')
A,B=(N.inv()*S.Matrix([Q(1,2)+z,Q(1,3)+E])).applyfunc(S.cancel)
T=S.factor(Q(9,8)*A+r**3*B-gam*(D0+D)*F-Q(1,4)-H)
assert S.cancel(T-(2*z+1)*(-2*j+2*z+1)/(16*(2*j-1)))==0
print('actual dirty physical row-five gate:',T)
assert S.factor(S.Matrix([[1,1,r],[1,1,r*r],[D0,D,0]]).det())==-3*j/4
print('all original nonorigin taps unique on both branches')
