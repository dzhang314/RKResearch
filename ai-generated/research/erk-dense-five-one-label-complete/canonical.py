"""Exact actual readout contact for the one-rough canonical late repeated pair."""
import sympy as S
Q=S.Rational
v,a=S.symbols('v a')
row=[[],[a],[1-1/(2*a),1/(2*a)],[-2+2/a,-2/a,4],[5-4/a,4/a,-4,1],
 [v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,-v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12],
 [(4*v**3-27*v*v+38*v-12)/12,-3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,
    -v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,1]]
for r in row[5:]:
 r[0]+=r[1]*(1-Q(2,3)/a)
 r[1]*=Q(2,3)/a
A=S.Matrix([r+[0]*(7-len(r))for r in row]);c=(A*S.ones(7,1)).applyfunc(S.cancel)
C=S.diag(*c)
p=lambda k:c.applyfunc(lambda x:x**k)
d=(A*c-p(2)/2).applyfunc(S.cancel); f=(A*d).applyfunc(S.cancel)
assert d==S.Matrix([0,-a*a/2,0,0,0,0,0])
W=v**3*(3*v*v-15*v+20)/16
def ev(p,i,j):return S.cancel((f[j]*p[i]-f[i]*p[j])/(f[j]-f[i]))
D=[(C*C*f,0,0),(A*C*f,a/3,W*a/3),(A*p(4)-p(5)/5,Q(4,15),4*W/15),
   (C*A*C*f,2*a/3,v*W*a/3)]
for p,x,y in D:
 assert S.cancel(ev(p,3,4)-x)==S.cancel(ev(p,5,6)-y)==0
print("two exact real pair reads; actual prime seven contact",S.factor(ev(D[-1][0],5,6)-W*ev(D[-1][0],3,4)))
