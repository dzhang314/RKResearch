from geometry7 import *
from functools import lru_cache
from math import prod
def solve(a,b):return sole(M(a),b)
def av(A,v):return [dot(row,v)for row in A]
def lt(v,A):return [sum((v[i]*A[i][j]for i in range(20)),Z)for j in range(20)]
def cp(c,j):return [x**j for x in c]
def zm(v,bound='1e-8'):
 for x in v:
  assert 0 in x and abs(x)<A(bound),x
def construct(pm=(0,1,2,3,4)):
 c,w,f,h,r=ordered(pm);y=[1-x for x in c];ell=[b*z for b,z in zip(w,f)]
 AA=[v+[Z]*(20-len(v))for v in g.Ao[:6]]
 low0=[cp(c,j)for j in range(4)]+[h];low1=[cp(c,j)for j in range(5)]+[h,f]
 basis=[cp(c,j)for j in range(6)]+[h,f,[t*z for t,z in zip(c,f)]]
 def output(v,scalar,fitdeg):
  raw=av(AA,v);ids=([2,4] if fitdeg==1 else [2,4,6])
  yy=[(raw[i]-scalar(c[i]))/nz(f[i])for i in ids];p=fit0([c[i]for i in ids],yy)
  out=[scalar(t)+z*p(t)for t,z in zip(c,f)];out[1]=raw[1];out[3]=raw[3]
  zm([a-b for a,b in zip(out,raw)])
  return out
 # On every weighted site: A c^3, A c^4, A f have the old polynomial discrepancies.
 rho3=av(AA,cp(c,3));r3=[a-t**4/4 for a,t in zip(rho3,c)];al=r3[2]/nz(f[2]);bet=(r3[1]-al*f[1])/nz(h[1]);zm([a-al*b-bet*d for a,b,d in zip(r3,f,h)])
 target0=[c,[t*t/2 for t in c],[t**3/3+v for t,v in zip(c,h)],[t**4/4+al*z+bet*v for t,z,v in zip(c,f,h)],f]
 tar4=output(cp(c,4),X**5*(O/5),1);tarf=output(f,P([]),1)
 # These two through-size-six outputs belong to the literal P5+fP1+h span.
 for v in (tar4,tarf):
  p0=X**5*(O/5)if v is tar4 else P([])
  pp=fit0([c[2],c[4]],[(v[i]-p0(c[i]))/f[i]for i in(2,4)])
  aa=(v[1]-p0(c[1])-f[1]*pp(c[1]))/nz(h[1]);zm([z-p0(t)-ff*pp(t)-aa*hh for z,t,ff,hh in zip(v,c,f,h)])
 tar=target0[:4]+[tar4,target0[4],tarf]
 def buildrow(i,vs,us):
  n=len(vs);row=solve([v[:n]for v in vs],[v[i]for v in us]);return row+[Z]*(20-n)
 AA.append(buildrow(6,low1,tar));tc5=output(cp(c,5),X**6*(O/6),2)
 vcf=[t*z for t,z in zip(c,f)];tcf=output(vcf,P([]),2)
 AA.append(buildrow(7,low1+[cp(c,5)],tar+[tc5]));zm([dot(AA[-1],vcf)-tcf[7]])
 for i in range(8,20):AA.append(buildrow(i,low1+[cp(c,5),vcf],tar+[tc5,tcf]))
 Y=lambda v,j:[t**j*z for z,t in zip(v,y)]
 bw=[Y(w,j)for j in range(7)];ry=[Y(r,j)for j in range(3)]
 def d(j,a):return [q-z/(j+1)for q,z in zip(lt(bw[j],a),bw[j+1])]
 def dif(x,z):return [a-b for a,b in zip(x,z)]
 def delta(AA,start,ends,src,left): # src is list of complete row differences.
  k=len(left);mat=M([v[start:start+k]for v in left]);out=AA
  for j in range(ends):
   bb=sole(mat,[row[j]for row in src])
   for i,z in enumerate(bb):
    if start+i>=j:out[start+i][j]+=z
    else:zm([z])
  return out
 # Sequentially set the five complete adjoints without changing low outputs.
 AA=delta(AA,18,20,[[-z for z in d(j,AA)]for j in range(2)],bw[:2])
 AA=delta(AA,17,20,[[Z]*20,[Z]*20,dif(r,d(2,AA))],bw[:3])
 def fitted(x):
  g=solve([[r[i],ry[1][i]]for i in (17,18)],[x[17],x[18]]);return [g[0]*z+g[1]*t for z,t in zip(r,ry[1])]
 da,ra=d(3,AA),lt(r,AA);fda,fra=fitted(da),fitted(ra)
 left=bw[:4]+[r];AA=delta(AA,15,20,[[Z]*20]*3+[dif(fda,da),dif(fra,ra)],left)
 # First the six residuals on V6. The first 9 physical columns span V6.
 acts=[bw[4],ell,ry[1],bw[5],Y(ell,1),ry[2]]
 def left_res(a):return [d(4,a),lt(ell,a),lt(ry[1],a),d(5,a),lt(Y(ell,1),a),lt(ry[2],a)]
 def restricted(a,vs,acts,patterns,i0,keep):
  nn=len(vs);basis=M([v[:nn]for v in vs]);nz(basis.det())
  res=[sole(basis,[-dot(rr,v)for v in vs])for rr in acts]
  return delta(a,i0,nn,[[Z]*nn]*keep+res,patterns)
 AA=restricted(AA,basis,left_res(AA),left+acts,9,5)
 zm(dif(av(AA,vcf),tcf));B7=[cp(c,j)for j in range(7)]+[h,[v*v for v in h]]+[ [z*t**j for t,z in zip(c,f)]for j in range(3)]
 # Both size-seven outputs now have quadratic discrepancy.
 zm(dif(av(AA,cp(c,5)),tc5))
 AA=restricted(AA,B7,left_res(AA)[:3],left+acts[:3],12,5)
 for x,z in [(d(0,AA),[Z]*20),(d(1,AA),[Z]*20),(d(2,AA),r),(d(3,AA),fda),(lt(r,AA),fra)]:zm(dif(x,z))
 for x in left_res(AA):
  for v in basis:zm([dot(x,v)])
 for x in left_res(AA)[:3]:
  for v in B7:zm([dot(x,v)])
 for vs,ts in zip(low1+[cp(c,5),vcf],tar+[tc5,tcf]):zm(dif(av(AA,vs),ts))
 return c,w,f,h,r,AA,basis,B7
