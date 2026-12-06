"""Symbolic proof of the one unresolved rounded-zero coefficient.

Use the published root gates and literal donor feature equations to show
R[8][7]=0 exactly; the physical fold preserves this zero at A[14,13].
"""
import sympy as S
def check():
 s,t,y=S.symbols('s t y');bb=4*s*t-6*s-3*t*t+4*t
 ds=s*(2*s-t)/(2*(t-2));do=t*t*(2*s-t)/(2*bb);al=t/(2*(t-2*s))
 beta=S.Rational(2,3)+al*(4*s/3-2)
 e2=lambda y:S.Rational(2,3)+beta*(y-1)
 Ls=s*s/2+ds
 p=S.factor((t**3/3+e2(t)*do-t*t/2-do)/(s*(s-1)));p0=S.factor(t*t/2+do-s*p)
 G=S.factor(S.interpolate([(1,S.Rational(1,2)),(s,S.factor((Ls-s**4/4)/ds)),(t,S.factor((p0+p*s**3-t**4/4)/do))],y))
 H=S.factor(S.interpolate([(1,0),(s,S.factor(-Ls/(2*ds))),(t,S.factor((-p0/2+s*ds*p)/do))],y))
 # Four donor columns: 1,s,t_old and the distinct actual t.
 D=S.Matrix([[1,1,-S.Rational(1,2),1,-S.Rational(1,2)],[s,s*s,ds,s**3,s*ds],[t,t*t,do,t**3,t*do],[0,0,1,0,t]])
 L=S.Matrix([-t*t/(2*(t-2)),3*t/(2*(t-2)),-t,-1/(t-2),1])
 assert all(S.factor(x)==0 for x in D*L)
 d=y*y*(2*s-t)*(y-t)/(2*(s*t+(s*t-2*s-t*t+t)*y))
 V=S.Matrix([y*y/2+d,y**3/3+e2(y)*d,al*(y-1)*d,y**4/4+G*d,H*d])
 assert S.factor(L.dot(V))==0
 # Source certifies first five donor columns independent. At y=x
 # its exact root gate mx=0 says d(x)=the rational formula above.
 # The target belongs to span of the first four donors; thus its
 # fifth donor coefficient is exactly zero. Reverse physical i=7,j=8
 # maps to lower-triangular 20-stage (14,13), unaffected by folds/taps.
 print('exact symbolic fifth-donor coefficient zero')
 return {'physicalEntry':[14,13],'reverseEntry':[8,7],'functional':['-t^2/(2*(t-2))','3*t/(2*(t-2))','-t','-1/(t-2)','1'],'exactIdentity':'annihilates first four donors and the target at d(y)=dn(y); first five donors independent; exact root mx=0'}
if __name__=='__main__':check()
