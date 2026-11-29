"""Exact rank-three local eliminations over Q(p,y), in both strict chronologies."""
import sympy as S
from itertools import combinations
p,y,q,x,r=S.symbols('p y q x r')
z=-S.Rational(1,2)
fc=S.factor
P=lambda c,k:c.applyfunc(lambda a:a**k)
for tag in 'AB':
 if tag=='A':
  e=[1,1,p];d=[z,y,0];v=[0,z*(y-z),p**2*(2*p-3)/4];L=-S.Rational(2,3)
  W=[0,0,-p**2*(p-1)/4];G=[z+S.Rational(1,4),y+S.Rational(1,4),p*p/2-p**4/4]
 else:
  e=[1,p,1];d=[z,0,y];L=4*p/3-2
  a=(3*p-2)*(y-z)/p;b=2*(1-p)*(y-z)/p**2
  v=[0,-p*p/4,z*a];W=[0,0,b*(-p*p/4)];G=[z+S.Rational(1,4),p*p/2-p**4/4,a+p**3*b-S.Rational(1,4)]
 c,d,v,W,G=map(S.Matrix,[e,d,v,W,G])
 A=S.zeros(4);A[1,0]=1
 if tag=='A':
  aa=y-z;A[2,0]=1-aa;A[2,1]=aa
  bb=fc((v[2]-z*p*p/2)/(y-z));aa=p*p/2-bb
  A[3,0]=p-aa-bb;A[3,1]=aa;A[3,2]=bb
 else:
  A[2,0]=p-p*p/2;A[2,1]=p*p/2;A[3,0]=1-a-b;A[3,1]=a;A[3,2]=b
 C0=A*S.ones(4,1);D0=A*C0-P(C0,2)/2;V0=A*D0
 for want,actual in [(c,C0),(d,D0),(v,V0),(W,A*V0),(G,A*P(C0,3)-P(C0,4)/4),(2*d/3+L*v,A*P(C0,2)-P(C0,3)/3)]:
  assert all(fc(i)==0 for i in actual[1:,:]-want)
 B=S.Matrix.hstack(d,v,P(d,2))
 def coeff(u):return [fc(i)for i in B.inv()*u]
 cv=coeff(v.multiply_elementwise(c));w=coeff(W);g=coeff(G)
 M=S.Matrix.hstack(c,P(c,2),d,v,P(c,3)).T
 H=M.T.nullspace()
 def dot(a,b):return sum(i*j for i,j in zip(a,b))
 def res(t,D,V):
  vec=[D,V,D**2];u=[t**2/2+D,t**3/3+S.Rational(2,3)*D+L*V,V,dot(w,vec),t**4/4+dot(g,vec)]
  return [fc(dot(k,u))for k in H]
 Vd=fc((cv[0]*x+cv[2]*x*x)/(1-cv[1]))
 rd,rc,rt=res(S.Integer(1),x,Vd),res(p,S.Integer(0),r),res(q,S.Integer(0),S.Integer(0))
 if tag=='A':
  dd=[-(p+1)*(x-y)*(2*x+1)/(12*y),-(2*p-1)*(x-y)*(2*x+1)/(12*y)]
  d0=2*p**3-3*p**2-4*r
  cc=[-p*(p-2)*d0/(6*(2*p-3)),-p*(p-2)*d0/(12*(2*p-3))]
  tg=[2*p*q-3*p-q,4*p*q-6*p-3*q*q+4*q]
  tt=[-q**2*t/12 for t in tg]
  assert fc(tg[1]-2*tg[0]+3*q*(q-2))==0 and fc(tg[0].subs(q,2)-(p-2))==0
 else:
  dd=[-(2*p-1)*(x-y)*(2*x+1)/(6*p*y),-(2*p-1)*(x-y)*(2*x+1)/(12*y)]
  cc=[(p+1)*(p*p+4*r)/12,-p*(p-2)*(p*p+4*r)/12]
  tg=[p*q+3*p-2*q,4*p*q-6*p-3*q*q+4*q]
  tt=[q*q*tg[0]/(12*p),-q*q*tg[1]/12]
  assert tg[0].subs(p,2)==6
  v0=fc(tg[1].subs(q,3*p/(2-p)))
  assert fc(v0*(p-2)**2/(p**2*(2*p-1)))==-9
 assert all(fc(a-b)==0 for u,w in [(rd,dd),(rc,cc),(rt,tt)]for a,b in zip(u,w))
 print(tag,'dirty:',rd,'repeat clean:',rc,'honest:',tg)
X,a=S.symbols('X a')
f=fc(S.integrate(X*(X-a)*(X-2*a),(X,0,q)))
assert fc(f-q*q*(q-2*a)**2/4)==0
print('doubled-grid primitive:',f)
