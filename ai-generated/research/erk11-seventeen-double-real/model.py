"""Direct rational repeated-terminal construction, with six literal physical donor residuals."""
from pathlib import Path
from primitives import H,polynomial,cardinal,ev,deriv,coefficient,linear
from math import factorial
def mul(a,b,Q):
 c=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
 return c
def dot(a,b,Q):return sum((x*y for x,y in zip(a,b)),Q(0))
def model(xs,Q,actual=False):
 z=Q(1,3);r,a,b,u,w,t,gap=xs;d=Q(19,25);Z=Q(0);O=Q(1);h=z/w;e=Q(2)*h;V=O-u
 Lstar=[Z,Z,Q(5,4)*w,-Q(5,12)*(Q(3)*w+Q(2)),Q(5,16)*(w+Q(3)),-Q(1,4)]
 pp5=[Z,Q(1,42),-Q(1,3),Q(4,3),-Q(2),O,Z];pp6=[Z,-Q(1,132),Q(5,33),-Q(10,11),Q(25,11),-Q(5,2),O]
 p5=ev(pp5,u);p6=ev(pp6,u);p=[p6*x-p5*y for x,y in zip(pp5,pp6)];G=[Z]*6
 for i in range(5,-1,-1):G[i]=p[i+1]+(u*G[i+1]if i<5 else Z)
 scale=ev(Lstar,w)/ev(G,z);G=[q*scale for q in G]
 s0=Q(3)*ev(G,e)-O;gm=[cardinal(G,k,Q)for k in range(6)]
 eps=[ev(G,r)-ev(Lstar,r/h)]
 S=[Z,z,r,a,b,d,t,u];D7=polynomial(S[:7],Q);omu=O/ev(D7,u)
 def cof(S):
  p=[polynomial(S[:i]+S[i+1:],Q)for i in range(len(S))]
  return p,[O/ev(v,s)for v,s in zip(p,S)]
 ca,om=cof(S);Bb=[[o*cardinal(g,k,Q)for o,g in zip(om,ca)]for k in range(1,6)]
 B=[row[:-1]+[(row[-1]-gm[k]/gap)/Q(2),(row[-1]+gm[k]/gap)/Q(2)]for k,row in enumerate(Bb,1)]
 th=[Q(2)*v/omu for v in om[:-1]]+[O,O]
 ca6,om6=cof(S[:6]);sgu=s0/gap
 sg=[-o*(Q(3)*ev(p,e)+sgu*ev(p,u)) for o,p in zip(om6,ca6)]+[Z,sgu,Z]
 S0=S+[u];yy=[x*(s-u)for x,s in zip(th,S0)];T=[[Z]*9 for i in range(9)]
 adj=[B[0],B[1],B[2],th,B[3]]
 rem=[]
 for j in [7,6,5,4,3]:
  fut=list(range(j+1,9));n=len(fut);target=[b1[j]-b1[-1]*th[j]for b1 in B[1:4]]
  if j<=5:target+=[beta*yy[j]+gamma*sg[j],B[4][j]-B[4][-1]*th[j]+l0*yy[j]+mu*sg[j]]
  tap=linear([[q[i]for i in fut]for q in adj[:n]],target[:n],Q)
  for q,v in zip(adj[n:],target[n:]):rem.append(dot([q[i]for i in fut],tap,Q)-v)
  for i,ad in zip(fut,tap):T[i][j]=ad
  if j==7:gamma=tap[0]/sgu;mu=(B[3][-1]*tap[0]-B[4][j]+B[4][-1])/sgu
  if j==6:beta=dot(th[j+1:],tap,Q)/yy[j];l0=(dot(B[3][j+1:],tap,Q)-B[4][j]+B[4][-1]*th[j])/yy[j]
 eps+=rem
 if not actual:return eps,(S,G,gm,gap)
 activeL=[ev(G,s)for s in S0];activeL[-2]=activeL[-2]+gap;activeL[-1]=activeL[-1]-gap
 x=S0[2:];Rat=[v/h for v in x];lp=deriv(Lstar,Q);lps=[ev(lp,s)for s in Rat]
 for i in range(3,9):
  T[i][2]=(h*(ev(Lstar,Rat[i-2])-activeL[i])-sum((T[i][j]*lps[j-2]for j in range(3,i)),Z))/lps[0]
 aa=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-Q(3),Q(4)],[-O,Q(6),-Q(4),O],
 [w*(Q(4)*w*w-Q(13)*w+Q(12))/Q(12),-Q(3,4)*w*w*(w-Q(2)),w*w*(w-O)/Q(3),-w*w*(w-Q(3))*(w-O)/Q(12),w*w*(w-Q(2))*(w-O)/Q(12)],
 [(Q(4)*w**3-Q(27)*w*w+Q(38)*w-Q(12))/Q(12),-Q(3,4)*w*(w*w-Q(6)*w+Q(4)),w*(w*w-Q(6)*w+Q(2))/Q(3),-w*(w-O)*(w*w-Q(6)*w+Q(6))/Q(12),w*(w-Q(4))*(w-O)**2/Q(12),O]]
 m=-(w*w-Q(6)*w+Q(4))/(w*(w-Q(2)));aa[6]=[(x+m*y)/(O+m)for x,y in zip(aa[6],aa[5]+[Z])]
 A=[[h*v for v in row]for row in aa];poly=[[Z]+[coefficient(v,w,Q)for v in row]for row in H['B']];old=poly[6];poly[5]=[a-m*b for a,b in zip(poly[5],old)];poly[6]=[(O+m)*v for v in old];dp=[deriv(p,Q)for p in poly]
 for i,t0 in enumerate(Rat):
  taps=T[i+2][2:i+2];A.append([h*ev(p,t0)-sum((g*ev(pp,s)for g,s in zip(taps,Rat)),Z)for p,pp in zip(poly,dp)]+taps)
 lit=lambda q:q[:1]+[Z]*5+q[1:]
 sig=lit(sg);sig[3]=Q(2);sig[4]=O
 return eps,(A,[lit(q)for q in B],lit(th),sig,S,G,gm,gap,activeL,[beta,gamma,l0,mu])
def bush(S,G,gm,gap,x,y,Q,output=False):
 Z=Q(0);O=Q(1);u=S[-1];V=O-u
 de=-gm[1]/V;se=gm[0]+de
 C=cardinal(mul(G,G,Q),0,Q)+Q(2)*ev(G,u)*de-Q(2)*ev(G,O)*se
 pu=polynomial(S[:-1]+[x,O],Q);pe=polynomial(S+[x],Q)
 ku=ev(pu,u);ke=ev(pe,O)
 iu=cardinal([Z]+pu,0,Q)-y*cardinal(pu,0,Q);ie=cardinal([Z]+pe,0,Q)-y*cardinal(pe,0,Q)
 result=C*ku*(u-y)*ie+gap*gap*iu*ie+se*se*ke*(O-y)*ku*(u-y)
 return result
