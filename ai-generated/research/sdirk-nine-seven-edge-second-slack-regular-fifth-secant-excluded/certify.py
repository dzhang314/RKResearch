from flint import nmod_mat as MM,nmod_poly as PP
from itertools import combinations
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
dat=json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/candidate-data.json').read_text())
D=dat['D'];CR=[[F(x)for x in row]for row in dat['cubic']]
ij=list(combinations(range(4),2))
def scan(p,q,z,m,swap=False):
 iv=lambda a:pow(int(a)%p,-1,p);M=lambda A:MM(A,p);T=(7*q+2)%p;t=2*q%p;c=3*q%p;B=1+m
 roots=lambda pol:[int(x)for x,ee in PP(pol,p).roots()]
 hk=roots([m,-2,1]);assert len(hk)==2;u,v=hk[::-1]if swap else hk
 pp=lambda x:(1+2*x-x*x)*iv(2)%p
 Y=2*t*(t*t-2*t+m)*iv((5+m)*t-4*B)%p;delta=(pp(t)+Y)%p
 def mu(n,j):
  f=[comb(j,k)*(-1)**(j-k)%p for k in range(j+1)]
  for _ in range(n):f=[(a-b)%p for a,b in zip([0]+[x*iv(i+1)for i,x in enumerate(f)],f+[0])]
  return sum(x*pow(T,i,p)*iv(i+1)for i,x in enumerate(f))%p
 hs=[0,u,v,t,z,c];ds=[iv(2),B*iv(2)%p,B*iv(2)%p,delta,delta]
 gr=[[pow(h,i,p)for h in hs]+[0]for i in range(5)]+[[d*pow(h,i,p)%p for d,h in zip(ds,hs)]+[0,pow(c,i,p)]for i in range(2)]
 assert M(gr).det();ww=M(gr).solve(M([[mu(4,i)]for i in range(5)]+[[0],[0]])).entries();ds.append(int(ww[6])*iv(ww[5])%p);pres=list(zip(hs,ds))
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
 def data_guards():
  cv=lambda x:x.numerator*iv(x.denominator)%p
  cq=[sum(cv(v)*pow(q,j,p)for j,v in enumerate(row))%p for row in CR]
  ev=lambda h,u:sum(v*pow(u,i,p)for i,v in enumerate(h))%p
  der=lambda h,u:sum(i*v*pow(u,i-1,p)for i,v in enumerate(h)if i)%p
  cvb=lambda tag:sum(pow(z,i,p)*sum(cv(F(v))*pow(q,j,p)for j,v in enumerate(row))for i,row in enumerate(dat[tag]))%p
  assert not ev(D,q)and not ev(cq,z)and not (m*cvb('shape_m')+cvb('shape_const'))%p
  vals=[D[-1]%p,der(D,q),cq[-1],der(cq,z),cvb('shape_m'),((5+m)*t-4*B)%p,(u-v)%p,int(M(gr).det()),int(ww[5])]
  assert all(vals);return vals
 def minor(K,cols):
  a=K.tolist();return next((sel,int(M([[a[i][j]for j in cols]for i in sel]).det()))for sel in combinations(range(len(a)),len(cols)) if M([[a[i][j]for j in cols]for i in sel]).det())
 print('source',p,q,z,m,'donors',u,v,'Dlc,Dprime,Clc,Cprime,A,L,donor gap,read det,w3',data_guards())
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
 for p,q,z,m in [(349,157,14,156),(383,311,319,335)]:
  for swap in (False,True):scan(p,q,z,m,swap)
