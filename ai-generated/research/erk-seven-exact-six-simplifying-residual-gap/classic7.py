"""General six-order seven-stage C(2), D(1), b2=0 chart with separated clocks."""
from pathlib import Path
from functools import cache
import sys,time,math
import sympy as S
q=S.Rational
u,v,w,x,y=S.symbols('u v w x y')
F=lambda z:S.factor(S.cancel(z))
def quad(nodes):
 X=S.Symbol('X');r=[]
 for i,xi in enumerate(nodes):
  P=S.Poly(math.prod(X-z for j,z in enumerate(nodes)if i!=j),X)
  z=sum(a/(k[0]+1)for k,a in P.terms())/P.eval(xi)
  r.append(F(z))
 return r
def make7(v=v,w=w,x=x,y=y):
 nodes=[q(0),v,w,x,y,q(1)]
 bs=quad(nodes);b=S.Matrix([[*bs[1:]]]);c=S.Matrix([v,w,x,y,1]);C=S.diag(*c)
 r=[F(b[i]*(1-c[i]))for i in range(5)]
 X=[]
 for i,c0 in enumerate([v,w,x]):
  a,b0=[z for k,z in enumerate([v,w,x])if k!=i]
  X.append(F((q(1,120)-(a+b0)/60+a*b0/24)/(c0*(c0-a)*(c0-b0))))
 alpha=(3-5*y)/120;beta=(2-3*y)/180
 Z1=F((w*alpha-beta)/(v*(w-v)));Z2=F((beta-v*alpha)/(w*(w-v)))
 xi=(3*w-1)/(360*v*(w-v));om=(1-3*v)/(360*w*(w-v))
 R=F(Z2/(x-y))
 # compatibility under w(v)=v/(15v^2-10v+2)
 eq=F(X[2]*R/r[2]-om)
 #print('compatibility',eq,flush=True)
 P=F((xi-X[2]*Z1/(r[2]*(x-y)))/(X[1]/r[1]-X[2]*(w-y)/(r[2]*(x-y))))
 Q=F((Z1-(w-y)*P)/(x-y))
 #print('a43',F(P/r[1]),flush=True)
 T=S.zeros(5)
 T[1,0]=F(P/r[1]);T[2,0]=F(Q/r[2]);T[2,1]=F(R/r[2]);
 T[3,0]=F((X[0]-P-Q)/r[3]);T[3,1]=F((X[1]-R)/r[3]);T[3,2]=F(X[2]/r[3])
 for j in range(4):T[4,j]=F((r[j]-sum(b[i]*T[i,j]for i in range(j+1,4)))/b[4])
 return T,b,c,bs
def ordinary(T,b,c,bs,eps=u):
 A=S.zeros(7);A[1,0]=eps;bfull=S.Matrix([[bs[0],0,*b]])
 for i in range(5):
  for j in range(i):A[i+2,j+2]=T[i,j]
  A[i+2,1]=F((c[i]**2/2-sum(T[i,j]*c[j]for j in range(i)))/eps)
  A[i+2,0]=F(c[i]-sum(A[i+2,j]for j in range(1,i+2)))
 return A,bfull
def verify(T,b,c):
 C=S.diag(*c);V=lambda n:c.applyfunc(lambda z:z**n)
 assert all(F(z)==0 for z in b*T-b*(S.eye(5)-C))
 for n,M,R in [(1,C,q(1,8)),(2,C,q(1,15)),(3,C,q(1,24)),(1,C*C,q(1,10)),(2,C*C,q(1,18))]:
  assert F((b*M*T*V(n))[0]-R)==0
 for n,R in [(1,q(1,30)),(2,q(1,72))]:
  assert F((b*C*T*T*V(n))[0]-R)==0
def main():
 T,b,c,bs=make7()
 print('a43 generic',T[1,0],flush=True)
 ws=v/(15*v*v-10*v+2)
 print('a43 on chart',F(T[1,0].subs(w,ws)),flush=True)
 print('chain7 residual',F((7*v*v*(1-3*v)/(w*(w-v))*T[1,0]-1).subs(w,ws)),flush=True)
 print('a43 numerator x degree',S.Poly(S.numer(F(T[1,0].subs(w,ws))),x).degree(),flush=True)
if __name__=='__main__':main()
