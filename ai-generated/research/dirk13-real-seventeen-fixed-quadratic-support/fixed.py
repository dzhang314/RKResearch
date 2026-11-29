from itertools import permutations,combinations
from math import prod
p=40849; X=[1,10540,20031,30959,32165,32431,40415]
iv=lambda z:pow(int(z)%p,-1,p)
def add(a,b):return [ ((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))]
def sc(a,s):return [(v*s)%p for v in a]
def ev(a,x):return sum(v*pow(x,j,p) for j,v in enumerate(a))%p
def integ(a):return [0]+[v*iv(j+1)%p for j,v in enumerate(a)]
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):c[i+j]=(c[i+j]+v*w)%p
 return c
def hull(x):
 h=[1]
 for q in x:h=mul(h,[-q,1])
 return h
def interp(x,a):
 z=[]
 for i,b in enumerate(a):
  h=hull(x[:i]+x[i+1:]);z=add(z,sc(h,b*iv(ev(h,x[i]))))
 return z
def mon(k):return [0]*k+[1]
def Sthird(t,u,a,d):
 A=2*t*d-2*a+1;B=6*t*a*d+t*d-6*a*a-2*a*d+3*a+d
 F=t*t*d+6*t*a*d-t*a-2*t*d-6*a*a-2*a*d+7*a+d-2
 return (2*u*d*F-A*B)%p
def special(t,u,x):
 k=(1-4*x*iv(5))%p; den=(5*k*k+22*k+5)%p
 assert den
 d=16*iv(den)%p;a=d*(t+k)%p
 return not Sthird(t,u,a,d)
def vert3(t,u,x):
 den=(u-t)*(6*t-2)%p
 assert den
 a=(t*(t+1)-u*(t-1)**2)*iv(den)%p
 g1=iv(2);g2=(g1+a*(t-1))%p
 assert g2
 Y=[1,t];gv=[g1,g2]
 # original first two ordinary scalar rows; virtual third is a HEAD-ONLY at u
 e2=(a+(t-1)*iv(2))%p;aa2=[(t-e2)%p,e2]
 aa1=[1,0]; aa3=[(-iv(t-1))%p,iv(t-1)]
 def TP(k):
  P=mon(k);J=integ(P)
  return [((sum(Aj[j]*pow(Y[j],k,p) for j in range(2))-ev(J,Y[i]))*iv(gv[i]))%p for i,Aj in enumerate([aa1,aa2])]
 def QP(k):return [sum(Aj[j]*gv[j]*pow(Y[j],k,p) for j in range(2))*iv(gv[i])%p for i,Aj in enumerate([aa1,aa2])]
 T=[[],[1],interp(Y,TP(2)),interp(Y+[u],TP(3)+[sum(aa3[j]*Y[j]**3 for j in range(2))%p])]
 Q0=interp(Y,QP(0))
 e3=(ev(Q0,u)-sum(aa3[j]*gv[j] for j in range(2)))%p
 Q1=interp(Y+[u],QP(1)+[(sum(aa3[j]*gv[j]*Y[j] for j in range(2))+e3*u)%p])
 def TT(P):
  out=[]
  for i,w in enumerate(P):out=add(out,sc(T[i],w))
  return out
 S=hull(Y); K=TT(S);assert ev(K,u)==0
 H=(ev(TT([0]+S),x)-x*ev(K,x))%p
 C=(x*ev(integ(S),x)-ev(integ([0]+S),x))%p
 P=interp(Y,[gv[j]*(Y[j]-u)%p for j in range(2)])
 L=(ev(Q1,x)-u*ev(Q0,x)-ev(TT(P),x))%p
 res=((ev(integ(S),x)*H+C*ev(K,x))*((x-u)*C-ev(P,x)*H)-ev(S,x)*(C*L*H-ev(integ(P),x)*H*H))%p
 return res==0,'R'
def search():
 badsp=[];badv=[];plane=[];badthird=[]
 for x in X:
  for k in range(1,6):
   for other in combinations([y for y in X if y!=x],k-1):
    S=hull([x]+list(other))
    if ev(integ(S),x)==0:plane.append((x,other))
 for w,y,z,q in permutations(X,4):
  t,u,x=[Y*iv(w)%p for Y in (y,z,q)]
  if (3*t-1)%p==0:badthird.append((w,y))
  if special(t,u,x):badsp.append((w,y,z,q))
  v,why=vert3(t,u,x)
  if v:badv.append((w,y,z,q,why))
 return plane,badthird,badsp,badv
if __name__=='__main__':
 cases=search();assert all(not a for a in cases)
 print('p=40849: all fixed-grid hull primitives through five labels nonzero at the observed label; 840 ordered quadruples exclude special fourth pivots and third-vertical continuations. All denominator guards nonzero.')
