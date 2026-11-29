"""Seven rational equations for a real released-mode three-shift prefix."""
from fractions import Fraction as Rat
from math import factorial,prod
from pathlib import Path
import json
H=json.loads(Path(__file__).with_name('head.json').read_text())
def polynomial(roots,Q):
 p=[Q(1)]
 for x in roots:p=[-x*p[0]]+[p[i-1]-x*p[i]for i in range(1,len(p))]+[p[-1]]
 return p
def ev(p,x):
 z=p[-1]
 for a in p[-2::-1]:z=a+x*z
 return z
def deriv(p,Q):return [Q(i)*p[i]for i in range(1,len(p))]
def cardinal(target,n,Q):
 return sum((v*Q(factorial(i),factorial(i+n+1))for i,v in enumerate(target)),Q(0))
def lift(t,Q):a=Rat(t);return Q(a.numerator,a.denominator)
def coefficient(h,w,Q):
 def cc(p):return ev([lift(v,Q) for v in p],w)
 return cc(h[0])/cc(h[1])
def linear(M,b,Q):
 # Chronological receiver coordinates, chosen with the unswapped clock order.
 a=[v.copy()+[c]for v,c in zip(M,b)];n=len(a)
 for j in range(n):
  for i in range(j+1,n):
   s=a[i][j]/a[j][j]
   for k in range(j+1,n+1):a[i][k]=a[i][k]-s*a[j][k]
 out=[Q(0)]*n
 for i in range(n-1,-1,-1):out[i]=(a[i][-1]-sum((a[i][j]*out[j]for j in range(i+1,n)),Q(0)))/a[i][i]
 return out
def circuit(xs,Q,actual=False):
 a,b,d,w,h,r,v=xs;O=Q(1);Z=Q(0)
 x=[r,a,b,d,Q(1,2),O,v];S=[Z]+x
 N=polynomial(S,Q);m1,m2=cardinal(N,1,Q),cardinal(N,2,Q)
 ca=[polynomial(S[:i]+S[i+1:],Q)for i in range(8)];om=[O/ev(p,y)for p,y in zip(ca,S)]
 q=[u*cardinal(p,1,Q)for p,u in zip(ca,om)];qH=q[1:];Y=[O-y for y in x]
 off=[0,1,2,3,4,5,7];ss=[S[i]for i in off]
 hh=w*w*(w-O)*(w*w-Q(6)*w+Q(4))/Q(24);hw=-(w*w-Q(6)*w+Q(4))/(w*(w-Q(2)))
 low=[Z,Z,Z,Q(2)*hh,hh,hw,O];thetaS=[Z]*8
 for ix in off:
  s=S[ix];cc=polynomial([S[j]for j in off if j!=ix],Q)
  thetaS[ix]=-(Q(3)*hh*ev(cc,Q(2)*h)+(hw+O)*ev(cc,w*h))/ev(cc,s)
 G0=w*w*(w-O)*(w**3-Q(2)*w*w-Q(14)*w+Q(32))/(Q(24)*(w-Q(2)))
 G1=h*w*w*(w-O)*(Q(4)*w**3-Q(23)*w*w+Q(36)*w-Q(8))/(Q(12)*(w-Q(2)))
 # The scaled ideal primitive leakage polynomial is evaluated at x/h.
 Lstar=[Z,Z,Q(5,4)*w,-Q(5,12)*(Q(3)*w+Q(2)),Q(5,16)*(w+Q(3)),-Q(1,4)]
 rat=[t/h for t in x];mx=ev(Lstar,rat[0])
 dr=[o*s/t for o,s,t in zip(om,S,q)];scale=mx/dr[1]
 mom=[sum((z*t*s**j for z,t,s in zip(thetaS,dr,S)),Z)for j in range(3)]
 slope=-(G0+scale*mom[0])/(mom[1]-x[0]*mom[0])
 LL=[z*(scale+slope*(s-x[0]))for z,s in zip(dr,S)];L=LL[1:]
 ug=G1+sum((z*t*s for z,t,s in zip(thetaS,LL,S)),Z)
 thraw=low.copy();thraw[0]=thetaS[0];thraw+=thetaS[1:];th=[k/thetaS[-1]for k in thraw]
 rr=[th[7+j]*qH[-1]/qH[j]for j in range(7)];V=Y[-1];W=Y[4]/V;X=Y[3]/V
 tg=rr[4]-W*W*(Q(4)-Q(3)*W)
 sg=(Q(4)*X+W-Q(3)*W*W)*rr[3]-(Q(4)-Q(3)*W)*X*X*((O-Q(3)*W)*X+Q(4)*W)
 beta=-O/(Q(4)-Q(3)*W)
 J=[[O]*7,Y,[y*y for y in Y],rr];B=[[Z for j in range(7)]for i in range(7)]
 for j in range(1,6):
  inds=list(range(j+1,min(j+5,7)));n=len(inds)
  rhs=[(Y[j]**(k+1)-rr[j]*V**(k+1))/Q(k+2)for k in range(3)]+[beta*(V-Y[j])*rr[j]]
  tap=linear([[row[i]for i in inds]for row in J[:n]],rhs[:n],Q)
  for i,t in zip(inds,tap):B[i][j]=qH[j]*t/qH[i]
 pd=deriv(Lstar,Q);Lp=[ev(pd,t)for t in rat]
 def first():
  for i in range(1,7):
   B[i][0]=(h*(ev(Lstar,rat[i])-L[i])-sum((B[i][j]*Lp[j]for j in range(1,i)),Z))/Lp[0]
 first()
 q4=[u*y**3/Q(24) for u,y in zip(qH,Y)]
 F=[];edge=[]
 for ss6,ee in zip(H['P'],H['Escalar']):
  P=[Z]+[coefficient(z,w,Q)for z in ss6];Pp=deriv(P,Q);E=lift(ee,Q)
  U=[c**5+h**5*(l*E-ev(Pp,t))for c,l,t in zip(x,L,rat)]
  e=[h**6*ev(P,t)+sum((B[i][j]*U[j]for j in range(i)),Z)for i,t in enumerate(rat)]
  F.append(sum((u*z for u,z in zip(q4,e)),Z)-Q(factorial(5),factorial(11)))
  edge.append(U[1]-U[0]*Lp[1]/Lp[0])
 residual=[m1,m2,ug,tg,sg,F[1]*edge[0]-F[0]*edge[1],F[2]*edge[0]-F[0]*edge[2]]
 if not actual:return residual,None
 # one remaining strict tap mode at j=1, supported on its five successors.
 inds=list(range(2,7));M=[[row[i]for i in inds[:-1]]for row in J]
 nu=linear(M,[-row[inds[-1]] for row in J],Q)+[O]
 delta=[z*qH[1]/qH[i]for z,i in zip(nu,inds)]
 payout=sum((z*q4[i]for z,i in zip(delta,inds)),Z)
 amount=-F[0]/(edge[0]*payout)
 for i,z in zip(inds,delta):B[i][1]=B[i][1]+amount*z
 first()
 # Seven-core old polynomial coefficients and physical strict rows.
 aa=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-Q(3),Q(4)],[-O,Q(6),-Q(4),O],
 [w*(Q(4)*w*w-Q(13)*w+Q(12))/Q(12),-Q(3,4)*w*w*(w-Q(2)),w*w*(w-O)/Q(3),-w*w*(w-Q(3))*(w-O)/Q(12),w*w*(w-Q(2))*(w-O)/Q(12)],
 [(Q(4)*w**3-Q(27)*w*w+Q(38)*w-Q(12))/Q(12),-Q(3,4)*w*(w*w-Q(6)*w+Q(4)),w*(w*w-Q(6)*w+Q(2))/Q(3),-w*(w-O)*(w*w-Q(6)*w+Q(6))/Q(12),w*(w-Q(4))*(w-O)**2/Q(12),O]]
 A=[[h*z for z in row]for row in aa]
 P=[[Z]+[coefficient(z,w,Q)for z in rr0] for rr0 in H['B']];dP=[deriv(p,Q)for p in P]
 for i,t in enumerate(rat):
  a0=[h*ev(p,t)-sum((B[i][j]*ev(dp,rat[j])for j in range(i)),Z)for p,dp in zip(P,dP)]
  A.append(a0+B[i][:i])
 out=[[q[0]/Q(factorial(k))]+[Z]*6+[u*y**(k-1)/Q(factorial(k))for u,y in zip(qH,Y)] for k in range(1,5)]
 return residual,(A,out,th,LL,edge,payout,beta,q,S)
