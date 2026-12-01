from flint import nmod_poly as F
import pencil as m
def ev(f,g,p):
 a={}
 for (j,k),x in f.to_dict().items():a[k]=(a.get(k,0)+int(x)*pow(g,j,p))%p
 return F([a.get(j,0) for j in range(int(f.degrees()[1])+1)],p)
def prime(n):return n>1 and all(n%j for j in range(2,1+int(n**.5)))
def check(p,g,u,v,a):
 iv=lambda t:pow(int(t)%p,-1,p);f,(B,K,T)=m.build(g,u,v,a);B,K,T=([[int(y)%p for y in row]for row in z]for z in [B,K,T]);assert all(int(i)%p==0 for i in f)
 de=(B[0][0]*B[1][1]-B[1][0]*B[0][1])%p;assert de and T[0][0]
 ro=T[1][0]*iv(T[0][0])%p;si=T[0][1]*iv(T[0][0])%p
 c4=(1-(K[0][1]-si*K[0][0])*iv(B[0][1]-si*B[0][0]))%p
 c5=(1-(K[1][0]-ro*K[0][0])*iv(B[1][0]-ro*B[0][0]))%p
 def lin(A,b):
  A=[[j%p for j in row]+[e%p]for row,e in zip(A,b)];n=len(A)
  for i in range(n):
   j=next(j for j in range(i,n) if A[j][i]);A[i],A[j]=A[j],A[i];r=iv(A[i][i]);A[i]=[q*r%p for q in A[i]]
   for j in range(n):
    if j!=i:r=A[j][i];A[j]=[(a-r*b)%p for a,b in zip(A[j],A[i])]
  return [w[-1]for w in A]
 t=g*v%p;beta=(1+2*v-v*v)%p;sd=(3*v-2)%p;k=(4*v-beta*(2-v))%p;ss=2*t*sd*iv(k)%p;assert sd and ss
 h=[0,t,2*t%p];nh=[0,0,t*ss%p];ns=[[],[t],[(2*t-ss)%p,ss]];h2=iv(2);off=g*g*h2%p
 def grow(c,second):
  d=[(off+g*x-h2*x*x+y)%p for x,y in zip(h,nh)];z=(c-g)%p;R=[[1]*len(h),[2*x*x-y-z*x for x,y in zip(h,nh)],[z*x-beta*y for x,y in zip(h,d)]]
  y=[z,0,-z*(off+g*z-h2*z*z)]
  if second:
   V3=(2*sd*(h[-1]-t)*h[-1]-2*k*nh[-1])%p;assert V3;dx=(c-a)%p
   R.append([2*k*dx*x+(ro*V3 if j==3 else 0)for j,x in enumerate(h)]);y.append(2*sd*dx*(z-t)*z)
  nt=lin(R,y);assert nt[-1];ns.append(nt);nh.append(sum(n*x for n,x in zip(nt,h))%p);h.append(z)
 grow(a,False);grow(c4,True)
 c=[(g+x)%p for x in h];z=[1]*5
 def N(z):return [sum(x*y for x,y in zip(r,z))%p for r in ns]
 def A(z):return [(a+g*b)%p for a,b in zip(N(z),z)]
 def C(z):return [a*b%p for a,b in zip(c,z)]
 def RR(z):return [(a-b-d)%p for a,b,d in zip(C(A(z)),A(C(z)),A(A(z)))]
 R=list(zip(*(RR(z)for z in [[1]*5,c,C(c),N(N(z))])))
 def res(z):
  x=lin(R[:4],z[:4]);return (sum(a*b for a,b in zip(x,R[4]))-z[4])%p
 L=[1-20*x+90*x*x-140*x**3+70*x**4 for x in c];d=[(y-h2*x*x)%p for x,y in zip(c,A(c))]
 out=(res(L),res([q*q for q in d]),res(N(N(d))),res(C(N(d))))
 left=lin(list(zip(*R[:4])),[-x for x in R[4]])+[1];sq=[x*x%p for x in d]
 assert all(sum(x*y for x,y in zip(left,t))%p==0 for t in zip(*R)) and sum(x*y for x,y in zip(left,sq))%p==(-out[1])%p
 clocks=[2*g if u==1 else g,1-c5,1-c4,1-a,1-g*(1+2*v),1-g*(1+v),1-g];xx=F([0,1],p);poly=F([1],p)
 for y in clocks:poly*=xx-y
 nod=int(poly.integral()(1));assert nod and out[1] and out[0]==out[2]==out[3]==0
 return dict(p=p,g=g,u=u,v=v,a=a,c4=c4,c5=c5,weights=ns,square=out[1],nodal=nod,clocks=[int(y)%p for y in clocks],left=left,columns=[list(s)for s in zip(*R)]+[sq],rho=ro,sigma=si)
