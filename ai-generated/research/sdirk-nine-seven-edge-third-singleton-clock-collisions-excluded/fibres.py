from flint import nmod_mat as MM,nmod_poly as PP
from itertools import combinations
from fractions import Fraction as F
from math import comb
from certify import data,red,d0 as diagData,diag
from functools import lru_cache
ij=list(combinations(range(4),2))
PLACES=[('first',409,2),('first',2539,2188),('second',107,42),('second',127,95)]
def head(tag,p,q):
 pws,z,ww=data()
 iv=lambda a:pow(int(a)%p,-1,p);c=3*q%p;T=(7*q+2)%p
 assert diagData[-1]%p and not red(diag,q,p) and red(diag.derivative(),q,p)
 def mu(n,j):
  f=[comb(j,k)*(-1)**(j-k)%p for k in range(j+1)]
  for _ in range(n):f=[(a-b)%p for a,b in zip([0]+[x*iv(i+1)for i,x in enumerate(f)],f+[0])]
  return sum(x*pow(T,i,p)*iv(i+1)for i,x in enumerate(f))%p
 roots=lambda pol:sorted(int(x)for x,ee in PP(pol,p).roots())
 if tag=='first':
  pol=[red(f,q,p)for f in pws];assert pol[2] and (pol[1]**2-4*pol[0]*pol[2])%p;ws=roots(pol);assert len(ws)==2
 else:ws=[red(ww,q,p)]
 M0,m1,m2=[mu(4,i)for i in range(3)];lam=mu(7,0);C3=lambda x:x**3-6*x*x+3*x+4;out=[]
 for w in ws:
  s=(6-w)%p
  if tag=='first':
   B=(1+2*c-c*c)%p;D=-B*C3(w)*iv((4+B)*w-4*B)%p;pp=(w*w-6*w+3+(4+B)*D*iv(B))%p
   W0=(-D*(m2-2*m1+(B-1)*M0)*iv((1-D)*(B-1)))%p;other=D
  else:
   zz=red(z,q,p);assert (zz+c-s)%p==0;pp=c*zz%p;D=(1+w*pp*iv(4))%p;B=16*D*iv((s-2)*pp+24*s-4*s*s-16)%p
   W0=(-B*(m2-s*m1+pp*M0)*iv((1-B)*pp))%p;other=B
  k=((4+B)*c-4*B)%p;E=(other+k*iv(6*B*lam)*(B*D*M0-(1-B)*(1-D)*W0))%p
  us=roots([B-1,-2,1]);xs=roots([pp,-s,1]);assert len(us)==len(xs)==2 and all(t%p for t in [B,B-1,D,D-1,B-D,k,pp,lam,C3(c)])
  assert c in (us if tag=='first'else xs)and c not in (xs if tag=='first'else us)
  U=B if tag=='first'else D;assert (E-U)%p
  print('complete head',tag,p,q,'Dprime',red(diag.derivative(),q,p),'missing w',w,'first/second/third e',B,D,E,'true R4 source',W0,'Kc,lambda',k,lam,'clock pairs',us,xs)
  out.append((w,us,xs,B,D,E))
 return out,mu
def scan(tag,p,q,arg,mu,swap=0):
 w,us,xs,B,D,E=arg;iv=lambda a:pow(int(a)%p,-1,p);M=lambda A:MM(A,p);c=3*q%p
 if swap&1:us=us[::-1]
 if swap&2:xs=xs[::-1]
 pres=list(zip([0,*us,*xs,c],[1,B,B,D,D,E]))
 roots=lambda pol:sorted(int(x)for x,ee in PP(pol,p).roots())
 phi=[(0,0),(1,0),(2,0),(0,1)];three=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)];four=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 def comp(points,modes,jm):
  def feat(ff):return M([[pow(x,i,p)*pow(y,j,p)%p for x,y in points]for i,j in ff])
  E=feat(phi);AA=feat(modes);a=AA.tolist();sel=next(c for c in combinations(range(len(a)),len(points))if M([a[i]for i in c]).rank()==len(points));A=M([a[i]for i in sel])
  pay=lambda ff:M([[0 if j+t0 else mu(jm,i+k)for k,t0 in ff]for i,j in phi]);tt=pay([modes[i]for i in sel]);X=tt*A.inv().transpose()
  def row(x,y):
   w=[(x[i]*y[j]-x[j]*y[i])%p for i,j in ij];return [w[5],-w[4],w[3],w[2],-w[1],w[0]]
  out=[row([int(E[i,j])for i in range(4)],[int(X[i,j])for i in range(4)])for j in range(len(points))]
  r0=M(out).rank()
  for i in range(len(a)):
   if i not in sel:
    v=[int(x)for x in (pay([modes[i]])-tt*(M([a[i]])*A.inv()).transpose()).entries()]
    for k in range(4):out.append(row(v,[int(j==k)for j in range(4)]))
  return M(out),r0,sel
 def minor(K,cols):
  a=K.tolist();return next((sel,int(M([[a[i][j]for j in cols]for i in sel]).det()))for sel in combinations(range(len(a)),len(cols)) if M([[a[i][j]for j in cols]for i in sel]).det())
 e6=int(M([[pow(x,i,p)*pow(y,j,p)%p for x,y in pres]for i,j in three]).det());assert e6;print('first six grade-three cardinal determinant',e6)
 P,r,sel=comp(pres,three,3);s4,det4=minor(P,range(4));chosen=M([P.tolist()[i]for i in s4]);RR,r=chosen.rref();assert r==4
 RR=RR.tolist();assert [row[:4] for row in RR[:4]]==[[int(i==j)for j in range(4)]for i in range(4)]
 pair=[((-int(row[4]))%p,(-int(row[5]))%p)for row in RR[:4]]+[(1,0),(0,1)]
 V=lambda n:[(a*n+b)%p for a,b in pair]
 grass=lambda w:(w[0]*w[5]-w[1]*w[4]+w[2]*w[3])%p
 g0=grass(V(0));gl=grass([a for a,b in pair]);g1=(grass(V(1))-gl-g0)%p;assert gl;lines=sorted(roots([g0,g1,gl]));assert len(lines)==2
 print('first paid rank-four rows/det',s4,det4,'Klein coefficients',(g0,g1,gl),'roots',lines)
 out=[]
 for line in lines:
  v=V(line);inv=iv(v[0]);sx=v[1]*inv%p;px=v[3]*inv%p;d0=-v[4]*inv%p;d1=v[2]*inv%p
  new=sorted(roots([px,-sx,1]));assert len(new)==2
  mid=[(x,(d0+d1*x)%p)for x in new];assert len(set(mid+pres))==8
  P,e,sel=comp(pres+mid,four,2);s6,d6=minor(P,range(6));assert P.rank()==6
  E= M([[pow(x,i,p)*pow(y,j,p)%p for x,y in pres+mid]for i,j in (four[k]for k in sel)]);detE=int(E.det());assert detE
  sw,r2,se2=comp(pres+mid[::-1],four,2);assert sw.rank()==6 and se2==sel
  print('line',line,'p01',v[0],'quadratic',(px,-sx%p,1),'f4',mid,'E8 rows/det',sel,detE,'line-rank before kernel',e,'final rows/det',s6,d6)
  out.append((p,line,[g0,g1,gl],lines,new,P.tolist(),s6,d6))
 return out
if __name__=='__main__':
 for tag,p,q in PLACES:
  heads,mu=head(tag,p,q)
  for ag in heads:
   for swap in range(4):scan(tag,p,q,ag,mu,swap)
