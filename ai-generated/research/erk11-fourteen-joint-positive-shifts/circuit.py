"""Exact straight-line clock equations for a sharp dense head and three genuine target rows."""
from math import factorial as fac,prod
from fractions import Fraction as F
def pol(xs,one):
 p=[one]
 for x in xs:p=[-x*p[0]]+[p[j-1]-x*p[j]for j in range(1,len(p))]+[p[-1]]
 return p
def ev(p,x):
 v=p[-1]
 for a in reversed(p[:-1]):v=v*x+a
 return v
def moment(p,k,j,Q):
 return sum((a*Q(fac(i+j),fac(i+j+k+1))for i,a in enumerate(p)),Q(0))
def solve(M,y):
 n=len(y);M=[r[:n]+[z]for r,z in zip(M[:n],y)]
 if n==5:M[3],M[4]=M[4],M[3]
 for j in range(n):
  q=M[j][j];M[j]=[u/q for u in M[j]]
  for i in range(n):
   if i==j:continue
   a=M[i][j];M[i]=[u-a*b for u,b in zip(M[i],M[j])]
 return [r[-1]for r in M]
def circuit(vs,Q,terminal=None):
 xi,s1,s2,s3,u,th=vs;O,Z=Q(1),Q(0);x=[xi,s1,s2,s3,Q(3,4),u,Q(9,10) if terminal is None else terminal];ds=x[1:6];ns=[Z]+x
 v=th*(Q(12)*th*th-Q(45)*th+Q(40))/(Q(15)*(th-Q(2))**2);lam=v**3*(Q(3)*v*v-Q(15)*v+Q(20))/Q(16);a=xi*v/th;b=Q(2)*xi/th
 HH=[a*(a-xi)*prod((a-s for j,s in enumerate(ds)if j!=k),start=O)-lam*b*(b-xi)*prod((b-s for j,s in enumerate(ds)if j!=k),start=O)for k in range(5)]
 N=[(h-HH[3])/(HH[4]-HH[3])for h in HH]
 M=[];S=[];prefix=[];old=[];cc=[None]*5
 for j in range(1,6):
  pp=pol(ns[:j+2],O);prefix.append(pp);r=6-j
  A=[[moment(pp,k,i,Q)for i in range(r)]for k in [1,2,3]]
  A+=[[Q(int(i==r-1))for i in range(r)],[moment(pp,4,i,Q) for i in range(r)]]
  f=pol([p for h,p in enumerate(ns[:-1])if h!=j+1],O);old.append(f);S.append([moment(f,k,0,Q)for k in (2,3,4)]+[Z,moment(f,5,0,Q)])
  M.append(A)
 out=[];extra=[]
 for j in [4,3]:
  n=5-j;co=solve(M[j],S[j][:n]);cc[j]=co
  ys=[sum((a*b for a,b in zip(row,co)),Z)for row in M[j]]
  out.extend(ys[k]-S[j][k]for k in range(n,3));extra.append([ys[k]-S[j][k]for k in (3,4)])
 for j in range(5):
  for k in [0,1]:S[j][3+k]+=extra[1][k]+N[j]*(extra[0][k]-extra[1][k])
 for j in [2,1,0]:
  n=5-j;cc[j]=co=solve(M[j],S[j][:n])
  vals=[sum((a*b for a,b in zip(row,co)),Z)for row in M[j]];out.extend(vals[k]-S[j][k]for k in range(n,5))
 assert len(out)==6
 B=[[Z]*7 for _ in range(7)]
 for j in range(1,6):
  inv=O/prod((x[j]-y for k,y in enumerate(ns[:-1])if k!=j+1),start=O)
  for i in range(j+1,7):B[i][j]=inv*ev(prefix[j-1],x[i])*ev(cc[j-1],x[i])
 QK=[]
 for k in range(1,6):
  w=[]
  for j,z in enumerate(ns):
   f=pol([y for l,y in enumerate(ns)if l!=j],O);w.append(moment(f,k,0,Q)/ev(f,z))
  QK.append(w)
 om=[O/prod((z-y for i,y in enumerate(ns)if i!=j),start=O)for j,z in enumerate(ns)]
 return out,(ns,B,QK,om,(a,b,lam),M,S,cc)
if __name__=='__main__':
 import mpmath as mp,json
 mp.mp.dps=130;Q=lambda n,d=1:mp.mpf(n)/d
 cen=list(map(mp.mpf,['.10186158','.31525671','.59543055','1.06727038','.4921230753541','.1884891691857']))
 F0=lambda *x:tuple(circuit(x,Q)[0])
 w=list(mp.findroot(F0,cen,solver='mdnewton',maxsteps=14,tol=mp.mpf('1e-110')));J=mp.jacobian(F0,w);M=J**-1
 BITS=448;U=2**BITS
 print('physical source root',[mp.nstr(z,30)for z in w]);print('root Jacobian det/raw row norm',mp.nstr(mp.det(J),20),mp.nstr(mp.mnorm(J,'inf'),12));print('max coeff',max(abs(y)for r in circuit(w,Q)[1][1]for y in r))
 data={'bits':BITS,'radius_exponent':125,'center':[int(mp.nint(y*U))for y in w],'inverse':[[int(mp.nint(M[i,j]*U))for j in range(6)]for i in range(6)]}
 from pathlib import Path
 Path(__file__).with_name('root.json').write_text(json.dumps(data,indent=2)+'\n')
