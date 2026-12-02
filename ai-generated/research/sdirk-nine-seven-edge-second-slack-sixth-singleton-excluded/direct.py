"""Separate integer-only strict-tap, null-feature and original signed-weight evaluations; interpolated padded Sylvesters."""
from math import comb,factorial,prod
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
  def calc(z,x):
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
   den=mu(2,mul([-e,1],ph));y=mu(2,mul([0,-e,1],ph))*inv(den)%p;S=fac([y,e]);gs=[ev(S,h)for h in H];r2=solve([[g*w%p for g,w in zip(gs,vec)]for vec in V],[mu(2,mul(S,f))for f in models])
   W=[]
   for j,h0 in enumerate(H[:5]):
    hp=(I-h0)%p;b0=(((4+be)*hp-4*be)*r2[j]-3*be*r3[j])*inv(2*(h0-r)*(h0-s)*hp)%p;d0=(r2[j]-ev(L2,hp)*b0)%p
    # Scale only to compare the *polynomial* determinants from the paper; all physical reads above were literal.
    g=(prod(h0-w for k,w in enumerate(H[:4])if k!=j)*(h0-a)*ev(U,c)*(c-h0)if j<4 else ev(U,c)*(c-a)*sc)%p
    scale=(2*g*(h0-x)*den*gs[j]*hp*(h0-r)*(h0-s))%p;W.append([scale*d0%p,scale*hp*d0%p,scale*b0*(F[j]-ev(L3,h0))%p])
   raw=[det([W[j]for j in ids])for ids in ((0,1,2),(0,1,3),(2,3,4))]
   div=[(z-c)**3,(z-c)**3*(z-u)*(z-v),(z-c)**3*(z-t)*(z-root)]
   return [v*inv(g)%p for v,g in zip(raw,div)]
  def syl(f,g,n):return det([[0]*i+h[::-1]+[0]*(n-1-i)for h in(f,g)for i in range(n)])
  grid=[]
  for z in range(p-1,-1,-1):
   if z in (u,v,t,c,a,e,r,s,I,root):continue
   xx=[]
   for x in range(24):
    if x in (u,v,t,z,c,a,e,r,s,I):continue
    try:v0=calc(z,x)
    except(ZeroDivisionError,ValueError,StopIteration):continue
    xx.append((x,v0))
    if len(xx)==5:break
   if len(xx)<5:continue
   AA=[[pow(x,j,p)for j in range(4)]for x,y in xx[:4]];ms=[solve(AA,[v[j]for x,v in xx[:4]])for j in range(3)]
   assert [ev(f,xx[-1][0])for f in ms]==xx[-1][1]
   grid.append((z,[syl(ms[0],f,3)for f in ms[1:]]))
   if len(grid)==48:break
  assert len(grid)==48;X=[[pow(z,i,p)for i in range(46)]for z,vv in grid[:46]];R,S=[solve(X,[v[j]for z,v in grid[:46]])for j in range(2)]
  assert R[-1]and S[-1]and all([ev(R,z),ev(S,z)]==v for z,v in grid[46:])
  result=syl(R,S,45);assert result;expected={(191,False):(53,41,152),(191,True):(53,150,39),(233,False):(48,65,75),(233,True):(48,168,158)}
  assert (R[-1],S[-1],result)==expected[p,sw]
  print('literal place',p,q,'donor',u,'240 unrelated lower-triangular reconstructions; 96 padded size-6 Sylvesters, degree-45 leads and size-90 Sylvester',R[-1],S[-1],result)
if __name__=='__main__':check(191,138);check(233,35)
