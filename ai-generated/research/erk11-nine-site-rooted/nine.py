"""Direct six physical late-donor gates and quadratic field defining equation. No Newton, cubic, or fit residuals in the certificate."""
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parent/'../erk11-fifteen-aligned-pair'))
from circuit import H,polynomial,ev,deriv,cardinal,coefficient,linear
from math import factorial
def circuit(xs,Q,actual=False):
 w,po,a,b,d,t,u=xs;Z=Q(0);O=Q(1);z=Q(665866,1000000);r=Q(144551,1000000);v=Q(3,4)
 h=z/w;e=Q(2)*h;sites=[Z,z,r,a,b,d,t,u,v];x=sites[2:]
 Lstar=[Z,Z,Q(5,4)*w,-Q(5,12)*(Q(3)*w+Q(2)),Q(5,16)*(w+Q(3)),-Q(1,4)]
 pp5=[Z,Q(1,42),-Q(1,3),Q(4,3),-Q(2),O];pp6=[Z,-Q(1,132),Q(5,33),-Q(10,11),Q(25,11),-Q(5,2),O]
 G=w*w*(w-O)*(w**3-Q(2)*w*w-Q(14)*w+Q(32))/(Q(24)*(w-Q(2)))
 lr=ev(Lstar,r/h);m=[[ev(pp5,s),ev(pp6,s)]for s in [z,r]]
 k,l=linear(m,[G*(z-po),lr*(r-po)],Q)
 pp=[k*aa+l*bb for aa,bb in zip(pp5+[Z],pp6)];L=[ev(pp,s)/(s-po)for s in sites]
 dot=lambda f,g:sum((s*b for s,b in zip(f,g)),Z)
 def cofs(S):
  ca=[polynomial(S[:i]+S[i+1:],Q)for i in range(len(S))]
  return ca,[O/ev(p,s)for p,s in zip(ca,S)]
 ca,om=cofs(sites);be=[]
 dl=dot(om,L)
 for m in range(1,6):
  q0=[o*cardinal(p,m,Q)for o,p in zip(om,ca)]
  adj=-dot(q0,L)/dl;be.append([v+adj*o for v,o in zip(q0,om)])
 th=[o*(s-po)for o,s in zip(om,sites)];th=[x/th[-1]for x in th]
 ca7,om7=cofs(sites[:7]);sg=[-Q(3)*o*ev(p,e)for p,o in zip(ca7,om7)]
 adj=(-O-dot(sg,L))/dot(om7,L);sg=[v+o*adj for v,o in zip(sg,om7)]+[Z,Z]
 b0,b1,b2,b3,b4=be;rr=[];T=[[Z]*9 for j in range(9)]
 D=[th[i]*(sites[i]-v)for i in range(9)]
 for j in [7,6,5,4,3]:
  fut=list(range(j+1,9));s=len(fut);top=[q[j]-q[-1]*th[j]for q in be[1:4]]
  if j<6:top+=[beta*D[j]+gamma*sg[j],b4[j]-b4[-1]*th[j]+l0*D[j]+mu*sg[j]]
  rows=[b0,b1,b2,th,b3];tap=linear([[qq[i]for i in fut]for qq in rows[:s]],top[:s],Q)
  for i,tap_i in zip(fut,tap):T[i][j]=tap_i
  rr.extend([dot([qq[i]for i in fut],tap)-rhs for qq,rhs in zip(rows[s:],top[s:])])
  if j==7:
   beta=tap[0]/D[j];l0=(b3[-1]*tap[0]-b4[j]+b4[-1]*th[j])/D[j]
  if j==6:
   gamma=(dot([th[i]for i in fut],tap)-beta*D[j])/sg[j]
   mu=(dot([b3[i]for i in fut],tap)-b4[j]+b4[-1]*th[j]-l0*D[j])/sg[j]
 residual=[w*w-Q(6)*w+Q(4)]+rr
 if not actual:return residual,None
 # First high donor r is computed by the fixed leakage requirement.
 rat=[s/h for s in x];lp=deriv(Lstar,Q);drv=[ev(lp,s)for s in rat]
 for i in range(3,9):
  T[i][2]=(h*(ev(Lstar,rat[i-2])-L[i])-sum((T[i][j]*drv[j-2]for j in range(3,i)),Z))/drv[0]
 aa=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-Q(3),Q(4)],[-O,Q(6),-Q(4),O],
 [w*(Q(4)*w*w-Q(13)*w+Q(12))/Q(12),-Q(3,4)*w*w*(w-Q(2)),w*w*(w-O)/Q(3),-w*w*(w-Q(3))*(w-O)/Q(12),w*w*(w-Q(2))*(w-O)/Q(12)],
 [(Q(4)*w**3-Q(27)*w*w+Q(38)*w-Q(12))/Q(12),-Q(3,4)*w*(w*w-Q(6)*w+Q(4)),w*(w*w-Q(6)*w+Q(2))/Q(3),-w*(w-O)*(w*w-Q(6)*w+Q(6))/Q(12),w*(w-Q(4))*(w-O)**2/Q(12),O]]
 A=[[h*z for z in row]for row in aa];P=[[Z]+[coefficient(z,w,Q)for z in row]for row in H['B']];dP=[deriv(row,Q)for row in P]
 for i,t0 in enumerate(rat):
  bil=T[i+2][2:i+2]
  A.append([h*ev(p,t0)-sum((g*ev(pd,s)for g,s in zip(bil,rat)),Z)for p,pd in zip(P,dP)]+bil)
 lit=lambda row:row[:1]+[Z]*5+row[1:]
 sigma=lit(sg);sigma[3]=Q(2);sigma[4]=O
 return residual,(A,[lit(row)for row in be],lit(th),sigma,sites,L,pp,[beta,gamma,l0,mu],ev(pp,po))
