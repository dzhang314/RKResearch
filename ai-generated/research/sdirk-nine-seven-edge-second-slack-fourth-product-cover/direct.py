"""Literal strict-prefix reconstruction of every coefficient of the 15 full free-fifth pencil minors, by a three-coordinate unisolvent grid."""
from math import comb,factorial,prod
from itertools import combinations
from hashlib import sha256
def check(p,q):
 inv=lambda a:pow(a%p,-1,p);T=7*q+2;t,c,a,e=[j*q%p for j in range(2,6)];S=(14*q-2)%p
 def ev(f,x):return sum(v*pow(x,j,p)for j,v in enumerate(f))%p
 def mul(f,g):
  o=[0]*(len(f)+len(g)-1)
  for i,v in enumerate(f):
   for j,w in enumerate(g):o[i+j]=(o[i+j]+v*w)%p
  return o
 def fac(hh):
  f=[1]
  for h in hh:f=mul(f,[-h,1])
  return f
 def mu(n,f):
  # Translate h=y-1 and directly iterate the true primitive minus the identity.
  a=[sum(w*comb(i,j)*(-1)**(i-j)for i,w in enumerate(f)if i>=j)%p for j in range(len(f))]
  for _ in range(n):a=[(x-y)%p for x,y in zip([0]+[z*inv(i+1)%p for i,z in enumerate(a)],a+[0])]
  return sum(v*pow(T,j,p)*inv(j+1)for j,v in enumerate(a))%p
 def solve(A,b):
  B=[[v%p for v in r]+[w%p]for r,w in zip(A,b)];n=len(A[0]);assert len(B)>=n
  for j in range(n):
   k=next(i for i in range(j,len(B))if B[i][j]);B[j],B[k]=B[k],B[j];g=inv(B[j][j]);B[j]=[v*g%p for v in B[j]]
   for i in range(len(B)):
    if i!=j:
     g=B[i][j];B[i]=[(t-g*v)%p for t,v in zip(B[i],B[j])]
  assert all(not r[-1]for r in B[n:]);return[r[-1]for r in B[:n]]
 def det(A):
  B=[[v%p for v in a]for a in A];ret=1
  for j in range(len(A)):
   k=next((i for i in range(j,len(B))if B[i][j]),None)
   if k is None:return 0
   if k!=j:ret=-ret;B[j],B[k]=B[k],B[j]
   g=B[j][j];ret=ret*g%p
   for i in range(j+1,len(B)):
    d=B[i][j]*inv(g)%p;B[i]=[(t-d*v)%p for t,v in zip(B[i],B[j])]
  return ret
 def L(n):return[sum(comb(n,j)*comb(j,k)*(-1)**(n-j)*inv(factorial(j))for j in range(k,n+1))%p for k in range(n+1)]
 def powmat(hs,n):return [[pow(h,j,p)for h in hs]for j in range(n)]
 P=lambda j:[0]*j+[1];lam=mu(7,[1]);L3,L4=L(3),L(4)
 def dot(A,v):return sum(a*b for a,b in zip(A,v))%p
 donors=[u for u in range(p)if (u*u-2*u-1)%p==0];assert len(donors)==2;answers=[]
 for sw in (False,True):
  u,v=donors[::(-1 if sw else 1)];Y=lambda h:(h*h-2*h-1)*inv(2)%p
  I=7*q%p;r=6*q%p;s=(8*q-2)%p;be=(1+q*(2-q))%p;L2=L(2);Us=fac([u,v,t]);root=mu(4,mul(Us,[0,1]))*inv(mu(4,Us))%p
  def calc(z,x,pi5):
   h=[0,u,v,t,z,c,x,a];U=fac(h[1:5]);sc=mu(4,U)*inv(lam)%p
   rr4=[0]+solve(powmat(h[1:6],5),[mu(4,P(i))for i in range(5)])+[0,0];Fc=lam*inv(rr4[5])%p
   s3=solve(powmat([c,x,a],3),[mu(3,[0]*i+L3)for i in range(3)]);wc=s3[0]*inv(Fc)%p
   H=h[1:];r3=solve(powmat(H,6)+[[int(i==4)for i in range(7)]],[mu(3,P(i))for i in range(6)]+[wc]);Fx=s3[1]*inv(r3[5])%p
   N=[[0]*8 for _ in range(8)];N[1][0],N[2][0]=u,v
   for i,F in[(3,0),(4,0),(5,Fc),(6,Fx)]:
    w=h[i];ct,cz=(0,0)if i<5 else solve([[Y(t),Y(z)],[t*Y(t),z*Y(z)]],[F,2*w*F*inv(3)%p]);assert i!=5 or not cz
    N[i][:3]=solve([[1,1,1],[0,u,v],[0,u*u,v*v]],[w-ct-cz,Y(w)-ct*t-cz*z,(F+w*Y(w))*inv(2)-ct*t*t-cz*z*z])
    if i>=5:N[i][3],N[i][4]=ct,cz
   N[7]=[(rr4[k]-sum(r3[i-1]*N[i][k]for i in range(1,7)))*inv(r3[6])%p for k in range(8)]
   assert [sum(w)%p for w in N]==h and not any(N[7][6:]);F=[1]*8
   for i in range(3):F=[dot(r,F)for r in N]
   G=[dot(r,F)for r in N];F,G=F[1:],G[1:];assert [(r3[j]*F[j])%p for j in(4,5,6)]==s3 and r3[6]*G[6]%p==lam
   V=powmat(H,5)+[F,[w*f%p for w,f in zip(H,F)],G];models=[P(i)for i in range(5)]+[L3,[0]+L3,L4]
   # Recover the ordinary annihilator directly on seven physical evaluations, with its h^4 coordinate one.
   ell=solve(list(map(list,zip(*V)))+[[int(j==4)for j in range(8)]],[0]*7+[1]);ph=[sum(o*s[i]for s,o in zip(models,ell)if len(s)>i)%p for i in range(5)]
   assert not mu(2,ph);den=mu(2,[0]+ph);sig=mu(2,[0,0]+ph)*inv(den)%p
   # The unknown pair has fixed sum and arbitrary product; observations here use the filtered R2, not raw guessed source weights.
   S=[pi5,-sig,1];gs=[ev(S,h)for h in H]
   r2=solve([[g*w%p for g,w in zip(gs,vec)]for vec in V],[mu(2,mul(S,f))for f in models])
   def trial(hp,B,j,di):
    return (((4+B)*hp-4*B)*r2[j]-3*B*r3[j])*inv(2*hp*di)%p
   ii=(0,1,2,3,4,6);data=[]
   for E0 in range(1,12):
    pi=(E0-1-I*(2-I))%p;ds=[(h*h-(14*q-2)*h+pi)%p for h in H]
    if any(not ds[j]for j in ii):continue
    obs=[]
    for j in ii:
     h=H[j];hp=(I-h)%p;wt=trial(hp,E0,j,ds[j]);d0=(r2[j]-ev(L2,hp)*wt)%p;md=(3*r3[j]-(hp-4)*r2[j]+2*hp*wt)*inv(4)%p
     g=(prod(h-w for k,w in enumerate(H[:4])if k!=j)*(h-a)*ev(U,c)*(c-h)if j<4 else ev(U,c)*(c-a)*sc if j==4 else ev(U,a)*(c-a))%p
     scale=2*g*(h-x)*den*gs[j]*hp*ds[j]%p
     obs.append([scale*d0*inv(E0)%p,scale*md%p,scale*wt*(F[j]-ev(L3,h))%p])
    data.append((E0,obs))
    if len(data)==3:break
   assert len(data)==3;W=[[]for _ in ii]
   for j in range(6):
    b0,b1,b2=[E0 for E0,l in data];p0,p1,p2=[l[j]for E0,l in data];assert p0[:2]==p1[:2]==p2[:2]and p0[1]==(I-H[ii[j]])*p0[0]%p
    s1=(p1[2]-p0[2])*inv(b1-b0)%p;s0=(p0[2]-b0*s1)%p;assert (s0+b2*s1)%p==p2[2];W[j]=p0[:2]+[s0,s1]
   # Grade-zero scale is not required in the field proof; directly check actual Md' where that trial denominator is legal.
   pi=-1-I*(2-I)
   for j in ii:
    h=H[j];hp=(I-h)%p;di=(h*h-(14*q-2)*h+pi)%p
    if not di:continue
    wt=trial(hp,0,j,di);assert (r2[j]-ev(L2,hp)*wt)%p==0
   mins=[]
   for ix in combinations(range(6),4):
    div=(z-c)**sum(j<4 for j in ix)
    if 4 in ix:div*=z-root
    if 3 in ix:div*=prod(z-H[ii[j]]for j in ix if j!=3)
    mins.append(det([W[j]for j in ix])*inv(div)%p)
   return mins
  def interpolate(grid,d):
   assert len(grid)==d+2;mat=[[pow(h,j,p)for j in range(d+1)]for h,value in grid[:d+1]];arr=[solve(mat,cc)for cc in zip(*(vv for base,vv in grid[:d+1]))]
   assert [ev(cc,grid[-1][0])for cc in arr]==grid[-1][1]
   return [v for cc in arr for v in cc]
  zz=[]
  for z in range(p-1,-1,-1):
   if z in (u,v,t,c,a,e,r,s,I,root):continue
   xx=[]
   for x in range(40):
    if x in (u,v,t,z,c,a,e,r,s,I):continue
    pp=[]
    for pi5 in range(24):
     try:ll=calc(z,x,pi5)
     except(ZeroDivisionError,ValueError,StopIteration):continue
     pp.append((pi5,ll))
     if len(pp)==6:break
    if len(pp)!=6:continue
    xx.append((x,interpolate(pp,4)))
    if len(xx)==6:break
   if len(xx)!=6:continue
   zz.append((z,interpolate(xx,4)))
   if len(zz)==12:break
  table=interpolate(zz,10);tab=[];pos=0
  for h in range(15):
   mat={}
   for l in range(5):
    for k in range(5):
     for j in range(11):
      v0=table[pos];pos+=1
      if v0:mat[j,k,l]=v0
   tab.append(mat)
  assert pos==len(table)
  dig=sha256()
  for mat in tab:
   for (j,k,l),v0 in sorted(mat.items()):dig.update(f'{j},{k},{l}:{v0};'.encode())
   dig.update(b'|')
  print('literal',p,q,'first donor',u,'432 checked original strict-prefix/modified-R2/signed-rank grid points; complete 15 normalized (z,x,pi) coefficient digest',dig.hexdigest())
if __name__=='__main__':check(191,138);check(233,35)
