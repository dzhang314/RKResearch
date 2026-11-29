from calc import *
import sys

def dp(y,g):
 PP=[[],[],[]];QQ=[[],[]]
 def target():
  return [O,-I,-I]+[inter(y[1:k+2],v)for k,v in enumerate(PP)if len(v)==k+1]
 def T(px):
  P0=target(); assert len(P0)>=len(px.c),(len(P0),len(px.c));return sum((pt*w for pt,w in zip(P0,px.c)),O)
 for j in range(1,len(y)):
  v=y[:j+1];x=y[j];gg=g[j];aa=[]
  for i in range(j+1):
   c=card(v,i);aa.append(c.integ()(x)+gg*T(c)(x))
  for k in range(3):
   read=(sum((a*t**(k+3)for a,t in zip(aa,v)),z)-x**(k+4)/(k+4))/gg
   if len(PP[k])<k+1:PP[k].append(read)
   else:assert read==inter(y[1:k+2],PP[k])(x)
  for k in range(2):
   read=sum((a*h*(t**k if k else o)for a,h,t in zip(aa,g,v)),z)/gg
   if len(QQ[k])<k+2:QQ[k].append(read)
   else:assert read==inter(y[1:k+3],QQ[k])(x)
 S=hull(y);q=inter(y,g);K0=T(S);A=certdiv(S.integ()+q*K0,S);LL=[];D=[];ks=[]
 for m,h in enumerate(QQ):
  if len(h)<m+2:break
  k,f=divmod(q*Y**m,S);L=inter(y[1:m+3],h)-T(f);E=certdiv(f.integ()-q*L,S);LL.append(L);D.append(E);ks.append(k)
 U=[];C=[]
 for m in range(1,len(LL)):
  U.append(K0*ks[m]-LL[m]+Y**m*LL[0]);C.append(Y**m*D[0]-A*ks[m]-D[m])
 xx=None
 if len(target())>len(S.c):
  # Y*S vanishes at previous sites; at X the physical new-row diagonal d_* must also pay A(Y S)=X A S. Thus J(YS)-Y J S + (q+beta S)(T(YS)-Y T S)=0.
  Jb=(Y*S).integ()-Y*S.integ();Tb=T(Y*S)-Y*K0
  # dividing by S is legitimate since previous recurrence ensures vanishing
  jj=certdiv(Jb+q*Tb,S);xx=(Tb,-jj)
 return S,q,K0,A-LL[0] if LL else O,D[0] if D else O,U,C,xx


def preliminary():
 q,t=t0,a
 gq=q**3/(6*(q-1));gt=t**3*(t-2*q)/(6*(q-1)*(q-2*t)); y=[z,q];g=[z,gq]
 # At site t the cubic S=Y(Y-q)(Y-t) vanishes pointwise. Its exact integral plus z TS must vanish.
 A=(q*q-3*q)/2;S=Y*(Y-q)*(Y-t);JJ=S.integ()(t);Ts=A+q+t-q*t
 assert 12*JJ==t**3*(2*q-t) and 2*Ts==(q-1)*(q-2*t) and not JJ+gt*Ts
 print('At first and second regular sites q,t, reduced tap z_q=q^3/[6(q-1)] and z_t=t^3(t-2q)/[6(q-1)(q-2t)].')

def main():
 q,t=t0,a;P=q*q-4*q*t+t*t;G=q*q-3*q*t+t*t;H=5*q*q-14*q*t+5*t*t
 gq=q**3/(6*(q-1));gt=t**3*(t-2*q)/(6*(q-1)*(q-2*t));y=[z,q,t];g=[z,gq,gt]
 S,pp,K,D,E,U,C,(l,c)=dp(y,g)
 F=K*c**2+D*c*l+E*l**2
 assert not (F*(200*(q-2*t)*(2*q-t)**2)-Y**2*(Y*P+q*t*(q+t))**2*(q-1)).c
 x=-q*t*(q+t)/P
 assert 10*(2*q-t)*P*l(x)==3*q*t*(q-1)*(q+t)*G
 assert 4*(q-2*t)**2*(2*q-t)**2*P**2*(D(x)**2-4*K(x)*E(x))==kk('9/4')*q**2*t**2*(q+t)**2*G**2
 assert 2*K(x)==(q-1)*(q-2*t)
 beta=(q+t)*(q*q-q*t+t*t)/(6*(q-1)*(q-2*t)*P)
 assert c(x)==l(x)*beta and not K(x)*beta**2+D(x)*beta+E(x)
 qx=pp(x)+S(x)*beta
 assert 6*(q-1)*P**4*qx==-(2*q-t)*H*(q+t)**2*t**3*q**3
 y.append(x);g.append(qx);S,pp,K,D,E,U,C,(l,c)=dp(y,g)
 V=c*U[0]-l*C[0]
 assert not (V*(60*(q-2*t)*(2*q-t)*H)-Y**2*(Y-x)**2*P**2).c
 print('Q(q,t): the third regular clock is the distinct double root -qt(q+t)/(q²-4qt+t²); the sole zero linear pivot has a zero discriminant and nonzero quadratic coefficient.')
 print('Q(q,t): after its forced slope the fourth regular eliminant is V(X)=X²(X-x3)² P²/[60(q-2t)(2q-t)(5q²-14qt+5t²)], identically. A fourth distinct nonzero regular site is impossible.')
if __name__=='__main__':preliminary();main()
