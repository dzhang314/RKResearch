"""Independent standard-library check using the six literal nodes (no paired remainder/cardinal matrices)."""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction
from math import comb,factorial
import json,gzip
def run(p,q,w=2,printed=True):
 dat=json.loads((Path(__file__).resolve().parents[1]/'sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
 archive=json.loads(gzip.decompress(Path(__file__).with_name('pencil.json.gz').read_bytes()))
 def ev(cs,x):return sum(z*pow(x,j,p)for j,z in enumerate(cs))%p
 inv=lambda x:pow(x%p,-1,p)
 def val(z):
  z=Fraction(z);return z.numerator*inv(z.denominator)%p
 def pc(cp):return ev([ev([val(k)for k in row],q)for row in cp],w)
 def frac(z):return pc(z[0])*inv(pc(z[1]))%p
 def det(M):
  a=[list(row)for row in M];d=1
  for j in range(len(a)):
   k=next((k for k in range(j,len(a))if a[k][j]%p),None)
   if k is None:return 0
   if k!=j:d=-d;a[k],a[j]=a[j],a[k]
   h=a[j][j];d=d*h%p
   for r in range(j+1,len(a)):
    v=a[r][j]*inv(h)%p;a[r]=[(t-v*y)%p for t,y in zip(a[r],a[j])]
  return d
 def cram(M,b):
  iv=inv(det(M));return [iv*det([[b[k]if j==i else a for j,a in enumerate(row)]for k,row in enumerate(M)])%p for i in range(len(b))]
 T=2+7*q
 def mu(n,k):
  return sum(comb(n,j)*comb(k,l)*(-1)**(n-j+k-l)*factorial(l)*inv(factorial(j+l+1))*pow(T,j+l,p)for j in range(n+1)for l in range(k+1))%p
 assert ev(dat['D'],q)==0
 s=6-w;P=pc(dat['product_num'])*inv(pc(dat['product_den']))%p;D=(1+w*P*inv(4))%p
 B=16*D*inv((4-w)*P-4*(w*w-6*w+4))%p;c=3*q%p
 roots=lambda co:[i for i in range(p)if not ev(co,i)]
 U=roots([B-1,-2,1]);X=roots([P,-s,1]);assert len(U)==len(X)==2
 three=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)]
 phi=[(0,0),(1,0),(2,0),(0,1)];ij=list(combinations(range(4),2))
 unit=[[int(i==j)for i in range(4)]for j in range(4)]
 def point(h,e,mode):return [pow(h,i,p)*pow(e,j,p)%p for i,j in mode]
 term=lambda V:(V[0]*V[5]-V[1]*V[4]+V[2]*V[3])%p
 taps=lambda u,v:[(a*u+b*v)%p for a,b in pp]
 pp=[[frac(z)for z in row]for row in archive['pencil']]+[[1,0],[0,1]]
 ss,pr=map(frac,archive['mod'][0]);gl=term(taps(1,0));assert gl and gl*frac(archive['lead_inv'][0][0])%p==1
 pars=roots([pr,-ss,1]);assert len(pars)==2
 alltest=[]
 for os,ot in product((1,-1),repeat=2):
  hs=[0,*U[::os],*X[::ot],c];es=[1,B,B,D,D]
  # Recover the third physical defect by scalar and marked equations, independent of the singleton-pole identity.
  V=[[pow(b,i,p)for b in hs]+[0]for i in range(5)]
  V.extend([[a*pow(h,i,p)%p for a,h in zip(es,hs)]+[0,pow(c,i,p)]for i in range(2)])
  mass=cram(V,[mu(4,i)for i in range(5)]+[0,0]);es.append(mass[6]*inv(mass[5])%p)
  A=[point(h,e,three)for h,e in zip(hs,es)];M=[];atoms=[]
  for i,(h,e)in enumerate(zip(hs,es)):
   L=cram(A,[int(j==i)for j in range(6)])
   H=[sum(b*mu(3,k+r)for b,(r,t)in zip(L,three)if t==0 and l==0)%p for k,l in phi];V0=point(h,e,phi);atoms.append((V0,H));M.append([det([V0,H,unit[a],unit[b]])for a,b in ij])
  assert all(sum(x*y for x,y in zip(row,taps(a,b)))%p==0 for row in M for a,b in ((1,0),(0,1)))
  sv,minor=next((tuple(ii),d)for ii in combinations(range(6),4)if(d:=det([M[j][:4]for j in ii])))
  assert minor and all(not term(taps(t,1))for t in pars)and term(taps(1,0))!=0
  draws=[]
  for t in pars:
   cp=taps(t,1);p01=cp[0];hs4=roots([cp[3]*inv(p01)%p,-cp[1]*inv(p01)%p,1]);assert len(hs4)==2
   pairs=[(h,(cp[2]*h-cp[4])*inv(p01)%p)for h in hs4];vs=[point(h,e,phi)for h,e in pairs]
   assert all(not det([a,b,*vs])for a,b in atoms)
   draws.append((t,pairs))
  alltest.append((es[-1],tuple((t,tuple(pairs))for t,pairs in draws),sv,minor))
 assert len({a[:2]for a in alltest})==1
 if printed:print('literal w=2 place',p,q,'four orderings; true singleton e',alltest[0][0],'; root-tagged fourth pairs',alltest[0][1],'; literal four-row minors',[x[3]for x in alltest])
 return gl,ss,pr,pars,[r[3]for r in alltest]
if __name__=='__main__':
 run(151,24);run(383,278)
