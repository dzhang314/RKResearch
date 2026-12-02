"""Independent stdlib audit: literal early taps, duplicate-split moments, dual null-vector calibration,
then *ordinary* nine-feature cardinal moments and integer Sylvesters (no signed cubic formula)."""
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
  for ty in range(5):
   pairs=[]
   for zz in range(p):
    z,x=(zz,[u,v,t,zz][ty])if ty<4 else(a,zz)
    U=fac([u,v,t,z]);lags=mu(3,mul(fac([x,a]),L3))
    msg=( (c-x)*mu(3,mul(U,[-a,1])) if ty<4 else(c-a)*mu(3,mul(U,[-x,1])) )*lam-mu(4,U)*lags
    if not msg%p:pairs.append((z,x))
   assert len(pairs)==(2 if ty==3 else 1)
   for z,x in pairs:
    h=[0,u,v,t,z,c,x,a];j=6 if ty<4 else 7;w4=[0]+solve(powmat(h[1:6],5),[mu(4,P(i))for i in range(5)])+[0,0];Fc=lam*inv(w4[5])%p
    # Products of the three actual length-three right feeds from weighted moments; never pool them across unrelated stages.
    s3=solve(powmat([c,x,a],3),[mu(3,[0]*i+L3)for i in range(3)]);wc=s3[0]*inv(Fc)%p
    def prefix(m):
     rr=solve(powmat(h[1:],6)+[[int(i==5)for i in range(1,8)],[int(i==j)for i in range(1,8)]],[mu(3,P(i))for i in range(6)]+[wc,m]);r3=[0]+rr;Fx=s3[1]*inv(r3[6])%p
     N=[[0]*8 for _ in range(8)];N[1][0],N[2][0]=u,v
     for i,F in [(3,0),(4,0),(5,Fc),(6,Fx)]:
      w=h[i];ct,cz=(0,0)if i<5 else solve([[Y(t),Y(z)],[t*Y(t),z*Y(z)]],[F,2*w*F*inv(3)%p]);assert i!=5 or cz==0
      N[i][:3]=solve([[1,1,1],[0,u,v],[0,u*u,v*v]],[w-ct-cz,Y(w)-ct*t-cz*z,(F+w*Y(w))*inv(2)-ct*t*t-cz*z*z])
      if i>=5:N[i][3],N[i][4]=ct,cz
     N[7]=[(w4[k]-sum(r3[i]*N[i][k]for i in range(7)))*inv(r3[7])%p for k in range(8)]
     assert not any(N[7][6:])and [sum(r)%p for r in N]==h
     F=[1]*8
     for z0 in range(3):F=[dot(r,F)for r in N]
     G=[dot(r,F)for r in N];F,G=F[1:],G[1:];assert [(r3[i]*F[i-1])%p for i in (5,6,7)]==s3 and r3[7]*G[6]%p==lam
     hh=h[1:];f=[P(i)for i in range(5)]+[L3,[0]+L3,L4];E=powmat(hh,5)+[F,[a*b%p for a,b in zip(hh,F)],G]
     sl=[mu(2,mul([-e,1],g))for g in f];tx=[mu(2,mul([0,-e,1],g))for g in f]
     # Solve for the annihilating *row*, then the unmodified physical weights, not the primary column normalization.
     left=solve(list(map(list,zip(*E)))+[sl],[0]*7+[1]);y=dot(left,tx);gap=[(t-y)*(t-e)%p for t in hh];assert all(gap)and y!=e
     w=solve([[a*b%p for a,b in zip(gap,row)]for row in E],[(a-y*b)%p for a,b in zip(tx,sl)])
     def tail(v,model):
      return solve([[1,1],[y,e]],[(mu(2,[0]*i+model)-sum(a*pow(t,i,p)*b for t,a,b in zip(hh,w,v)))%p for i in (0,1)])
     ws=tail([1]*7,[1]);F+= [v*inv(w)%p for v,w in zip(tail(F,L3),ws)];G+= [v*inv(w)%p for v,w in zip(tail(G,L4),ws)];w+=ws
     residual=(mu(2,mul(L3,L3))-sum(a*f*f for a,f in zip(w,F)))%p
     return residual,y,hh+[y,e],F,G
    ss,y,*_=prefix(1);tt,y2,*_=prefix(2);assert y==y2;A=(2*tt-ss)%p;B=(A-ss)%p
    assert A*B;m=B*inv(A)%p
    for h0 in (3,5,11):assert prefix(h0)[:2]==((A-B*inv(h0))%p,y)
    zz,y,sites,F,G=prefix(m);assert zz==0
    # No dependence on the signed R1 formula: nine cardinal tests on actual (h,F3) values.
    B0=powmat(sites,6)+[[pow(h,j,p)*f%p for h,f in zip(sites,F)]for j in range(3)];assert det(B0);f=[P(i)for i in range(6)]+[[0]*i+L3 for i in range(3)]
    ks=solve(B0,[mu(1,mul([0,-S,1],e))for e in f]);ns=solve(B0,[mu(1,e)for e in f]);assert all((k+n*h*(S-h))%p for k,n,h in zip(ks,ns,sites))
    feats=[([1]*9,[1]),(sites,[0,1]),(F,L3),([h*v%p for h,v in zip(sites,F)],[0]+L3)];grid=[]
    for z0 in range(p-1,-1,-1):
     poly=[z0,-S,1];de=[ev(poly,h)for h in sites]
     if not all(de):continue
     rr=solve([[v*d%p for v,d in zip(r,de)]for r in B0],[mu(1,mul(poly,g))for g in f])
     def read(i,jj):
      a,af=feats[i];b,bf=feats[jj];return(mu(1,mul(af,bf))-sum(w*r*s for w,r,s in zip(rr,a,b)))%p
     Gs=[det([[read(i,jj)for jj in(0,1,j)]for i in range(3)])*prod(de)%p for j in(2,3)];grid.append((z0,Gs))
     if len(grid)==11:break
    mat=[[pow(h,j,p)for j in range(10)]for h,value in grid[:10]];pol=[solve(mat,[v[j]for h,v in grid[:10]])for j in (0,1)]
    assert all(g[4]and not any(g[5:])for g in pol)and [ev(g,grid[10][0])for g in pol]==grid[10][1]
    res=det([[0]*j+g[:5][::-1]+[0]*(3-j)for g in pol for j in range(4)]);assert res
    answers.append((ty,z,x,y,m,res))
 assert len(answers)==12 and sorted(r[1:]for r in answers[:6])==sorted(r[1:]for r in answers[6:])
 print('literal complete place',p,q,'both donor orders, six raw individual split solves and independent cardinal Sylvesters (case,z,x,y,m,res)',answers[:6])
if __name__=='__main__':check(191,138);check(233,35)
