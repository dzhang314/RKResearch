"""Strict rectangular-prefix reconstruction, including actual rowwise old-clock collisions."""
from math import prod
def go(p,q):
 iv=lambda v:pow(v%p,-1,p);I=7*q%p;T=(I+2)%p;t,c,nom=[i*q%p for i in(2,3,4)]
 def ev(f,h):return sum(a*pow(h,j,p)for j,a in enumerate(f))%p
 def hi(f):g=[0]+[v*iv(j+1)%p for j,v in enumerate(f)];g[0]=-ev(g,-1)%p;return g
 def n(f):g=hi(f);return [(g[j]-(f[j]if j<len(f)else 0))%p for j in range(len(g))]
 def mu(k,f):
  for _ in range(k):f=n(f)
  return ev(hi(f),T-1)*iv(T)%p
 def solve(A,B,free=1):
  R=[[v%p for v in row]+[w%p]for row,w in zip(A,B)];nc=len(A[0]);idx=[];i=0
  for j in range(nc):
   k=next((k for k in range(i,len(R))if R[k][j]),None)
   if k is None:continue
   R[i],R[k]=R[k],R[i];d=iv(R[i][j]);R[i]=[u*d%p for u in R[i]]
   for k in range(len(R)):
    if i!=k:
     a=R[k][j];R[k]=[(v-a*w)%p for v,w in zip(R[k],R[i])]
   idx.append(j);i+=1
  if any(row[-1]for row in R[i:]):return None
  out=[free]*nc
  for l,h in enumerate(idx):out[h]=(R[l][-1]-sum(R[l][j]*free for j in range(nc)if j not in idx))%p
  return out,len(idx)
 def solve0(A,B):s,r=solve(A,B);assert r==len(A[0]);return s
 P=lambda j:[0]*j+[1];lam=mu(7,[1]);L3=n(n(n([1])));L4=n(L3);u,v=sorted(h for h in range(p)if (h*h-2*h-1)%p==0);Y=lambda h:(h*h-2*h-1)*iv(2)%p
 def prefix(z):
  H=[0,u,v,t,z,c];rr4=[0]+solve0([[h**k%p for h in H[1:]]for k in range(5)],[mu(4,P(k))for k in range(5)]);rr5=[0]+solve0([[h**k%p for h in H[1:4]]for k in range(3)],[mu(5,P(k))for k in range(3)])+[0,0];F=lam*iv(rr4[5])%p;N=[[0]*8 for _ in range(8)];N[1][0],N[2][0]=u,v
  for i in (3,4,5):
   w=H[i];ct=0 if i<5 else F*iv(Y(t))%p;fc=ct*Y(t)%p;N[i][:3]=solve0([[1,1,1],[0,u,v],[0,u*u,v*v]],[w-ct,Y(w)-ct*t,(fc+w*Y(w))*iv(2)-ct*t*t]);N[i][3]=ct
  return H,rr4,rr5,N,F
 def trial(z,r,s,occ):
  H,r4,r5,N,Fc=prefix(z);old=H[1:]+[r,s];Ma=[[pow(h,j,p)for h in old]+[0,0]for j in range(6)]+[[0]*4+[Fc*pow(c,j,p),0,0,pow(r,j,p),pow(s,j,p)]for j in range(3)]
  rhs=[mu(3,P(j))for j in range(6)]+[mu(3,[0]*j+L3)for j in range(3)];sp=solve(Ma,rhs,3)
  if sp is None:return None
  sol,rank=sp;R3=[0]+sol[:7];w1,w2=R3[6:8]
  if not w1*w2%p:return None
  for j in range(6):
   a=(r4[j]-sum(R3[i]*N[i][j]for i in range(6)))%p;v1=(((I+3*H[j])*r4[j]-r5[j])*iv(4)-sum(H[i]*R3[i]*N[i][j]for i in range(6)))%p
   N[6][j]=(s*a-v1)*iv((s-r)*w1)%p;N[7][j]=(v1-r*a)*iv((s-r)*w2)%p
  H+= [r,s];assert [sum(row)%p for row in N]==H and N[6][5]*N[7][5]%p
  g=[1]*8
  for j in range(4):
   g=[sum(v*w for v,w in zip(row,g))%p for row in N]
   if j==2:f3=g[1:]
  f4=g[1:];assert (sol[7]%p==w1*f3[5]%p and sol[8]%p==w2*f3[6]%p)
  basis=[[pow(h,j,p)for h in old]for j in range(4)]+[f3,[h*g%p for h,g in zip(old,f3)],f4];models=[P(j)for j in range(4)]+[L3,[0]+L3,L4]
  # An invertible literal seven-feature matrix also on fourth/early coincident shifts.
  co=solve0(list(map(list,zip(*basis))),[-h**4%p for h in old]);prof=P(4)
  for f,v in zip(models,co):
   for j,g in enumerate(f):prof[j]=(prof[j]+g*v)%p
  assert mu(3,prof)==mu(3,[0]+prof)==mu(2,prof)==0;D=mu(2,[0]+prof);YY=mu(2,[0,0]+prof)
  d0,d1,y0,y1={191:(149,74,181,71),233:(226,209,143,165)}[p];assert (D,YY)==((d0+d1*z)%p,(y0+y1*z)%p)
  return (z,r,s,rank,D,YY)
 # Vacuous rank controls are avoided: requested collisions use original weighted
 # moment systems with every late extremal weight and descending tap live.
 n0=mu(3,[0]+L3)-c*mu(3,L3);n1=mu(3,[0,0]+L3)-c*mu(3,[0]+L3);special=n1*iv(n0)%p;ans=[]
 for kind in ('generic','c','z','first'):
  found=None
  for z in range(2,p):
   if z in (u,v,t,c,nom):continue
   for s in ([special]if kind=='c'else range(1,p)):
    r=c if kind=='c'else z if kind=='z'else u if kind=='first'else 47
    if r==s or nom in(r,s)or s in(u,v,t,z,c)or (kind=='generic'and r in(u,v,t,z,c)):continue
    try:found=trial(z,r,s,kind)
    except(ValueError,TypeError):continue
    if found is not None:break
   if found is not None:break
  assert found is not None;ans.append((kind,found))
 print('literal true high-feature/marked-column controls',p,q,'(case, z, fourth pair, linear moment rank, D,Y)',ans)
if __name__=='__main__':go(191,138);go(233,35)
