import sympy as S
from itertools import combinations
y,c,k1,k2,kc,ky=S.symbols("y c k1 k2 kc ky")
Q=S.Rational
Ys=[1,2,2,c]; R=[Q(1,2),-2,1,c**2*(2-c)/2]; b=[1,1,0,1]; K=[k1,k2,0,kc]
tap=S.Matrix([[0,0,0,0],[4,0,0,0],[-Q(4,3),Q(1,6),0,0],
              [c**2*(c-1)/3,c**2*(c-1)/12,(1-c)*R[3],0]])
B=[S.Matrix([Y**j*l for Y,l in zip(Ys,b)])for j in range(1,6)]
RV=S.Matrix(R)
YR=S.Matrix([Y*r for Y,r in zip(Ys,R)])
C=S.Matrix([[R[i]*Ys[i]**j for j in range(3)]+[K[i]] for i in range(4)])

assert S.factor(C.det()+c**2*k2*(c-2)**2*(c-1)/4)==0
A=list(map(S.factor,C.inv()*(tap*B[3]-B[4]/5)))
D=list(map(S.factor,C.inv()*tap*YR))
Apol=S.factor(A[0]+A[1]*y+A[2]*y*y)
Dpol=S.factor(D[0]+D[1]*y+D[2]*y*y)
assert A[3]==4/(15*k2) and D[3]==-2/(3*k2)
rows=S.Matrix.hstack(B[0],B[1],B[2],RV,B[3],YR).T
col=S.Matrix([1,Q(2,3),-(y-2)/2,y-1,-Apol,-Dpol])
rhs=S.Matrix([y*y/2,y**3/3,y**4/4,0,y**5/5+A[3]*ky,D[3]*ky])
nm=rows.row_join(col)
no=nm.row_join(rhs)
m1=S.factor(nm[[0,1,2,3,4],:].det())
m2=S.factor(nm[[0,1,2,3,5],:].det())
assert S.factor(m1+Q(2,5)*m2-4*c*(y-c)*(c-2)*(c-1)*(y-2)/5)==0
assert S.factor(m1.subs(y,c)+(c-1)*(c**3*(3*c*c-15*c+20)*k2-16*kc)/(15*c*k2))==0
P1=4*c**2*y**2*(y-c)*(c-2)**2*(y-2)**2
P2=-c**2*y**2*(y-c)*(c-1)*(y-1)*(2*c*y-5*c-5*y+12)
Pc=-4*y**2*(y-2)**2*(y-1)
Py=4*c**2*(c-2)**2*(c-1)
assert S.factor(no.det()+2*(y-c)*(y-2)*(P1*k1+P2*k2+Pc*kc+Py*ky)/(15*c*k2*(c-2)))==0
print("exact six-law coefficient and scalar compatibility identities")
