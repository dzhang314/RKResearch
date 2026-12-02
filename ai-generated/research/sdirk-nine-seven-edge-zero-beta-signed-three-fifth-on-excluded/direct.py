"""Independent strict prefix matrices + forward and raw quadrature moments; no bridge arithmetic imports."""
from math import comb,factorial
from itertools import combinations
def at(p,q,z,sw):
 inv=lambda n:pow(n%p,-1,p);t,c,a,e=[j*q%p for j in(2,3,4,5)];T=(7*q+2)%p;Y=lambda h:(h*h-2*h-1)*inv(2)%p
 u,v=[i for i in range(p)if (i*i-2*i-1)%p==0]
 if sw:u,v=v,u
 x=(q+2*z-2)%p;hs=[0,u,v,t,z,c,x,a]
 def prod(A,B):
  rr=[0]*(len(A)+len(B)-1)
  for i,f in enumerate(A):
   for j,g in enumerate(B):rr[i+j]=(rr[i+j]+f*g)%p
  return rr
 def mu(j,A):
  f=[]
  for d,w in enumerate(A):
   while len(f)<=d:f.append(0)
   for k in range(d+1):f[k]=(f[k]+w*comb(d,k)*(-1)**(d-k))%p
  for _ in range(j):f=[(y-x)%p for x,y in zip(f+[0],[0]+[w*inv(i+1)for i,w in enumerate(f)])]
  return sum(w*pow(T,i,p)*inv(i+1)for i,w in enumerate(f))%p
 def solve(A,y): # rectangular with unique solution, including overdetermined compatibility
  b=[[x%p for x in row]+[w%p]for row,w in zip(A,y)];r=0
  for j in range(len(A[0])):
   k=next((k for k in range(r,len(b))if b[k][j]),None)
   if k is None:return None
   b[r],b[k]=b[k],b[r];v=inv(b[r][j]);b[r]=[k*v%p for k in b[r]]
   for k in range(len(b)):
    if k!=r:
     v=b[k][j];b[k]=[(t-v*m)%p for t,m in zip(b[k],b[r])]
   r+=1
  if any(row[-1]for row in b[r:]):return None
  return [row[-1]for row in b[:r]]
 def lag(n):return[sum(comb(n,i)*(-1)**(n-i)*comb(i,j)*inv(factorial(i))for i in range(j,n+1))%p for j in range(n+1)]
 L3,L4=lag(3),lag(4);one=[1]
 rr4=[0]+solve([[pow(h,j,p)for h in hs[1:6]]for j in range(5)],[mu(4,[0]*j+one)for j in range(5)])+[0,0];lam=mu(7,one);Fc=lam*inv(rr4[5])%p
 # Scalar weights plus the independent c product from a two-mark projected path.
 II=hs[1:];Z=prod([-x,1],[-a,1]);Qcc=mu(3,prod(Z,L3));wc=Qcc*inv((c-a)*(c-x)*Fc)%p
 rr3=[0]+solve([[pow(h,j,p)for h in II]for j in range(6)]+[[int(h==c)for h in II]],[mu(3,[0]*j+one)for j in range(6)]+[wc]);Fx=mu(3,prod(prod([-c,1],[-a,1]),L3))*inv((x-c)*(x-a)*rr3[6])%p
 A=[[0]*8 for _ in range(8)];A[1][0],A[2][0]=u,v
 for i,F in [(3,0),(4,0),(5,Fc),(6,Fx)]:
  h=hs[i];N3=F
  if i in (3,4):T1,T2=0,0
  else:
   T1,T2=solve([[Y(t),Y(z)],[t*Y(t)%p,z*Y(z)%p]],[F,2*h*F*inv(3)%p]);assert i!=5 or not T2
  sm=solve([[1,1,1],[0,u,v],[0,u*u,v*v]],[h-T1-T2,Y(h)-t*T1-z*T2,(F+h*Y(h))*inv(2)-t*t*T1-z*z*T2]);A[i][:3]=sm
  if i in(5,6):A[i][3],A[i][4]=T1,T2
 for j in range(8):A[7][j]=(rr4[j]-sum(w*r[j]for w,r in zip(rr3[:7],A[:7])))*inv(rr3[7])%p
 assert [sum(row)%p for row in A]==hs and not A[7][6]
 F=[[1]*8]
 for _ in range(4):F.append([sum(t*v for t,v in zip(row,F[-1]))%p for row in A])
 Phi=[[pow(h,j,p)for h in hs]for j in range(5)]+[F[3],[h*y%p for h,y in zip(hs,F[3])],F[4],[inv(2)]+[0]*7]
 mod=[[0]*j+one for j in range(5)]+[L3,[0]+L3,L4,[0]]
 # Direct simultaneous solve: sum delta_i Phi_i + y int[(X-e)model] = int[X(X-e)model].
 L=[row+[mu(2,prod([-e,1],ff))]for row,ff in zip(Phi,mod)];y0=[mu(2,prod([0,-e,1],ff))for ff in mod];sol=solve(L,y0);assert sol is not None
 y=sol[-1];R=[w*inv((h-y)*(h-e))%p for h,w in zip(hs,sol[:8])]
 # Independent literal two unknown weights and two true F3 products at the actual late sites.
 pol=lambda j:[0]*j+[1]
 m=lambda j:(mu(2,pol(j))-sum(w*pow(h,j,p)for w,h in zip(R,hs)))%p
 n=lambda j:(mu(2,prod(pol(j),L3))-sum(w*pow(h,j,p)*f for w,h,f in zip(R,hs,F[3])))%p
 Wy,We=solve([[1,1],[y,e]],[m(0),m(1)]);Cy,Ce=solve([[1,1],[y,e]],[n(0),n(1)]);assert Wy and We
 ls=(sum(w*f*f for w,f in zip(R,F[3]))+Cy*Cy*inv(Wy)+Ce*Ce*inv(We))%p;target=mu(2,prod(L3,L3));assert ls!=target
 G=(m(0)*m(2)-m(1)**2)%p;print('direct place',p,'donors',u,v,'Rx^2 raw 9/9 unique y,e',y,e,'individual late readings',Wy,We,'literal paid square',ls,'versus',target,'normalized Gram difference',(target-ls)*G%p)
if __name__=='__main__':
 for p,q,z in ((263,108,209),(457,314,102)):
  for sw in (False,True):at(p,q,z,sw)
