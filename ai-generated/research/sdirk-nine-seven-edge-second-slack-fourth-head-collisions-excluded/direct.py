"""Independent raw split-mass and strict-head control, with ordinary R1 cardinals at free fifth products."""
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
    h=[0,u,v,t,z,c,x,a];splitindex=6 if ty<4 else 7;w4=[0]+solve(powmat(h[1:6],5),[mu(4,P(i))for i in range(5)])+[0,0];Fc=lam*inv(w4[5])%p
    # Products of the three actual length-three right feeds from weighted moments; never pool them across unrelated stages.
    s3=solve(powmat([c,x,a],3),[mu(3,[0]*i+L3)for i in range(3)]);wc=s3[0]*inv(Fc)%p
    def prefix(m):
     rr=solve(powmat(h[1:],6)+[[int(i==5)for i in range(1,8)],[int(i==splitindex)for i in range(1,8)]],[mu(3,P(i))for i in range(6)]+[wc,m]);r3=[0]+rr;Fx=s3[1]*inv(r3[6])%p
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
     H=h[1:];V=powmat(H,5)+[F,[t*g%p for t,g in zip(H,F)],G];prof=[P(i)for i in range(5)]+[L3,[0]+L3,L4]
     ell=solve(list(map(list,zip(*V)))+[[int(i==4)for i in range(8)]],[0]*7+[1]);ph=[sum(v*r[i]for r,v in zip(prof,ell)if i<len(r))%p for i in range(5)]
     assert mu(2,ph)==0;den=mu(2,[0]+ph);sig=mu(2,[0,0]+ph)*inv(den)%p;su=mu(4,fac([u,v,t,z]))*inv(lam)%p;I=7*q%p
     rho=[0,1,2,3,4,6] if ty<4 else[0,1,2,4,5];healthy=[i for i in rho if ty>=4 or i!=ty] # indices now in the literal H=(u,v,t,z,c,x,a)
     from itertools import combinations
     def at(y,e):
      p5=y*e%p;Q=fac([y,e]);de=[ev(Q,h)for h in H];rr=solve([[w*d%p for w,d in zip(row,de)]for row in V],[mu(2,mul(Q,f))for f in prof])
      def tail(vec,f):return solve([[1,1],[y,e]],[(mu(2,[0]*i+f)-sum(w*pow(h,i,p)*v for h,w,v in zip(H,rr,vec)))%p for i in (0,1)])
      ww=tail([1]*7,[1]);ft=tail(F,L3);F1=F+[g*inv(w)%p for g,w in zip(ft,ww)];hs=H+[y,e];A=powmat(hs,6)+[[pow(h,j,p)*v%p for h,v in zip(hs,F1)]for j in range(3)];fs=[P(i)for i in range(6)]+[[0]*i+L3 for i in range(3)]
      p0=solve(A,[mu(1,mul([0,2-14*q,1],f))for f in fs]);p1=solve(A,[mu(1,f)for f in fs]);samples=[]
      for B in range(1,12):
       Z=(B-1-I*(2-I))%p;Dq=[(h*h-(2*I-2)*h+Z)%p for h in H]
       if any(not Dq[j]for j in healthy):continue
       l=[]
       for j in healthy:
        h0=H[j];hp=(I-h0)%p;bw=(p0[j]+Z*p1[j])*inv(hp*Dq[j])%p;dw=(rr[j]-ev(L(2),hp)*bw)%p;md=(3*r3[j+1]-(hp-4)*rr[j]+2*hp*bw)*inv(4)%p
        U=fac(H[:4]);g=prod(h0-o for k,o in enumerate(H[:4])if k!=j)*(h0-a)*ev(U,c)*(c-h0)*(h0-x)if j<4 else ev(U,c)*(c-a)*su*(c-x)if j==4 else (x-c)*(x-a)*ev(U,x)if j==5 else ev(U,a)*(c-a)*(a-x)
        scale=2*g*den*de[j]*hp*Dq[j]%p;l.append([scale*dw*inv(B)%p,scale*md%p,scale*bw*(F[j]-ev(L3,h0))%p])
       samples.append((B,l))
       if len(samples)==3:break
      assert len(samples)==3;M=[]
      for k in range(5):
       (b0,p0x),(b1,p1x),(b2,p2x)=samples;r0,r1,r2=p0x[k],p1x[k],p2x[k];assert r0[:2]==r1[:2]==r2[:2]and r0[1]==(I-H[healthy[k]])*r0[0]%p
       n1=(r1[2]-r0[2])*inv(b1-b0)%p;n0=(r0[2]-b0*n1)%p;assert (n0+b2*n1)%p==r2[2];M.append(r0[:2]+[n0,n1])
      return [det([M[j]for j in ix])for ix in combinations(range(5),4)]
     seen=set();grid=[]
     for y0 in range(p-1,0,-1):
      e0=(sig-y0)%p;pi=y0*e0%p
      if not pi or y0==e0 or pi in seen or y0 in H or e0 in H:continue
      try:pts=at(y0,e0)
      except(ZeroDivisionError,ValueError,StopIteration):continue
      seen.add(pi);grid.append((pi,pts))
      if len(grid)==6:break
     if len(grid)<6:return None
     aa=[[pow(pi,j,p)for j in range(5)]for pi,vv in grid[:5]];pol=[solve(aa,[v[j]for pi,v in grid[:5]])for j in range(5)];assert [ev(f,grid[-1][0])for f in pol]==grid[-1][1]
     assert pol[0][-1]
     for j in range(1,5):
      sl=pol[j][:]
      while sl and not sl[-1]:sl.pop()
      if not sl:continue
      n=len(sl)-1;Rr=det([[0]*i+pol[0][::-1]+[0]*(n-i-1)for i in range(n)]+[[0]*i+sl[::-1]+[0]*(3-i)for i in range(4)])
      if Rr:return sig,pol,Rr
     assert False,'no literal univariate veto'
    good=[]
    for m in range(1,8):
     try:r0=prefix(m)
     except(ZeroDivisionError,ValueError,StopIteration):continue
     if r0 is not None:good.append((m,r0))
     if len(good)==2:break
    assert len(good)==2 and good[0][1]==good[1][1];sg,pol,rt=good[0][1];answers.append((ty,z,x,sg,rt))
 assert len(answers)==12
 print('independent literal place',p,q,'12 donor-order heads, each at two arbitrary split masses; fifth-pair cardinals, free signed scale and true 4x4 incidences',answers)
if __name__=='__main__':check(191,138);check(233,35)
