"""Exact low-row checks for the full-frame quadratic-defect label pruning."""
import sympy as S
Q=S.Rational
b,j,D,r,y,s=S.symbols("b j D r y s")
dA=-Q(1,2)
Db=j-b*b/2
E=[Q(2,3),(j-b**3/3)/Db]
F=[Q(0),-j/(2*Db)]
det=lambda a:S.factor(S.Matrix(a).det(method="domain-ge"))
t=[det([[1,b,-1],[1,b*b,-e],[dA,Db,-f]]) for e,f in zip(E,F)]
assert S.cancel(t[0]+(b*b-b+j)/3)==0
assert S.cancel(t[1]+b*b*(b**3-b*b-2*b*j+3*j)/(3*(b*b-2*j)))==0
assert (b**3-b*b-2*b*j+3*j).subs(b,Q(3,2))==Q(9,8)
jr=r*b*(1-b)/(3-2*r)
D=S.cancel(Db.subs(j,jr))
aa=D*r*r/(2*D+b)
bb=r*r/(2*(2*D+b))
assert S.cancel(aa+b*bb-r*r/2)==0
assert S.cancel(aa+b*b*bb-r**3/3)==0
assert S.cancel(dA*aa+D*bb)==0
gam=S.factor((aa+b**3*bb-r**4/4)/(dA*aa))
M=S.Matrix([[1,b,r,y*y/2],[1,b*b,r*r,y**3/3],[dA,D,0,0],[1-gam*dA,b**3,r**3,y**4/4]])
assert S.cancel(M[:3,:3].det()+b*r*r*(b-1)/(2*(2*r-3)))==0
assert S.cancel(M.det(method='domain-ge')+b*r*r*y*y*(b-1)*(r-y)**2/(8*(2*r-3)))==0
rr=Q(3,2)
x,z=(S.Matrix([[1,rr],[1,rr**2]]).inv()*S.Matrix([y*y/2,y**3/3])).applyfunc(S.cancel)
assert S.factor(Q(9,8)*x+rr**3*z-y**4/4)==-y*y*(2*y-3)**2/16
assert (S.Rational(9,8)-rr**4/4)/(-S.Rational(9,16))==Q(1,4)
print("original first clean/dirty chronological minors and zero-label clean gate")

for case in ('one','other'):
 j=b-b*b if case=='one' else b*b*(1-b)/(3-2*b)
 D=[dA,S.cancel(j-b*b/2)]
 E=[Q(2,3),S.cancel((j-b**3/3)/D[1])]
 F=[Q(0),S.cancel(-j/(2*D[1]))]
 oldg=[Q(0),-j/2];oldh=[-Q(1,4),j-b**4/4]
 labels=[Q(1),b]
 i=0 if case=='one' else 1
 k=1-i
 C=S.Matrix([[1,b],[1,b*b]])
 x,z=(C.inv()*S.Matrix([labels[i]**2/2+r,labels[i]**3/3+r*E[i]])).applyfunc(S.cancel)
 assert S.cancel(D[0]*x+D[1]*z-r*F[i])==0
 g4=S.cancel(D[0]*x)
 h4=S.cancel(x+b**3*z-labels[i]**4/4)
 Gcoef=S.factor((g4-oldg[i]*r/D[i])/(r*(r-D[i])))
 Hcoef=S.factor((h4-oldh[i]*r/D[i])/(r*(r-D[i])))
 u,v=(C.inv()*S.Matrix([labels[k]**2/2+s,labels[k]**3/3+s*E[k]])).applyfunc(S.cancel)
 g5=S.cancel(F[k]*s-v*D[1]) if i==0 else S.cancel(u*D[0])
 h5=S.cancel(u+b**3*v-labels[k]**4/4)
 rG=S.factor((g5-oldg[k]*s/D[k])/(s-D[k]))
 rH=S.factor((h5-oldh[k]*s/D[k])/(s-D[k]))
 cross=S.factor(rG*Hcoef-rH*Gcoef)
 expect=-b*(b-1)/(12*r) if i==0 else b*(b-1)*(2*b-3)/(12*r)
 assert S.cancel(cross-expect)==0
 print("actual other-group variation cross",case,cross)
