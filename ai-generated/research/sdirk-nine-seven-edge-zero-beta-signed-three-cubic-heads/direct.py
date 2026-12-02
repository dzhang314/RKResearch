"""Independent literal stage-word and Leibniz/Sylvester-free checks, complete selected head residues."""
import json
from math import factorial,comb
from pathlib import Path
data=json.loads(Path(__file__).with_name('candidate-data.json').read_text())
def read(p,q,z,swap=False):
 inv=lambda d:pow(int(d)%p,-1,p);ev=lambda a,h:sum(w*pow(h,i,p)for i,w in enumerate(a))%p
 u,v=[h for h in range(p)if (h*h-2*h-1)%p==0]
 if swap:u,v=v,u
 t,c,a=[i*q%p for i in (2,3,4)];x=(q+2*z-2)%p;T=(7*q+2)%p
 cq=[ev(poly,q)for poly in data['cubic']]
 der=lambda v,h:ev([i*w for i,w in enumerate(v)][1:],h)
 assert (data['D'][-1]%p)*der(data['D'],q)*cq[-1]*der(cq,z)*T and not ev(data['D'],q)and not ev(cq,z)
 def integrate(n,j):
  return sum((-1)**(n-i+j-k)*comb(n,i)*comb(j,k)*factorial(k)*inv(factorial(k+i+1))*pow(T,k+i,p)for k in range(j+1)for i in range(n+1))%p
 def prod(a,b):
  out=[0]*(len(a)+len(b)-1)
  for i,v in enumerate(a):
   for j,w in enumerate(b):out[i+j]=(out[i+j]+v*w)%p
  return out
 def factors(hh):
  out=[1]
  for h in hh:out=prod(out,[-h,1])
  return out
 def fit(n,F):return sum(u*integrate(n,j)for j,u in enumerate(F))%p
 def lag(n):
  return [sum((-1)**(n-i)*comb(n,i)*comb(i,j)*inv(factorial(i))for i in range(j,n+1))%p for j in range(n+1)]
 def card(hh,j):return factors(hh[:j]+hh[j+1:])
 hs=[0,u,v,t,z,c,x,a];Y=lambda h:(h*h-2*h-1)*inv(2)%p;U=factors(hs[1:5]);lam=integrate(7,0);w4c=fit(4,U)*inv(ev(U,c))%p;Fc=lam*inv(w4c)%p
 nu=lambda i,j:fit(3,prod(lag(3),factors([i,j])))
 wc=nu(x,a)*inv((c-x)*(c-a)*Fc)%p
 outer=hs[1:5]+hs[6:]
 rw=[]
 for j,o in enumerate(outer):
  f=card(outer,j);rw.append((fit(3,f)-wc*ev(f,c))*inv(ev(f,o))%p)
 r3=[0]+rw[:4]+[wc]+rw[4:];Fx=nu(c,a)*inv((x-c)*(x-a)*r3[6])%p
 assert Fx and r3[7]
 N=[[0]*8 for _ in hs];N[1][0]=u;N[2][0]=v
 def bind(i,h,F,ut,uz):
  a0=Y(h)-ut*t-uz*z;b0=(F+h*Y(h))*inv(2)-ut*t*t-uz*z*z
  n2=(b0-u*a0)*inv(v*(v-u))%p;n1=(a0-v*n2)*inv(u)%p
  N[i][0]=(h-ut-uz-n1-n2)%p;N[i][1]=n1;N[i][2]=n2
  if i>=5:N[i][3]=ut;N[i][4]=uz
 bind(3,t,0,0,0);bind(4,z,0,0,0);bind(5,c,Fc,Fc*inv(Y(t))%p,0)
 bind(6,x,Fx,Fx*(3*z-2*x)*inv(3*(z-t)*Y(t))%p,Fx*(2*x-3*t)*inv(3*(z-t)*Y(z))%p)
 r4=[0]+[fit(4,card(hs[1:6],j))*inv(ev(card(hs[1:6],j),hs[j+1]))%p for j in range(5)]+[0,0]
 N[7]=[(r4[j]-sum(r3[i]*N[i][j]for i in range(7)))*inv(r3[7])%p for j in range(8)]
 assert N[7][6]==N[7][7]==0 and [sum(row)%p for row in N]==hs
 def tap(v):return[sum(a*b for a,b in zip(row,v))%p for row in N]
 fs=[[1]*len(hs)]
 for i in range(5):fs.append(tap(fs[-1]))
 assert fs[3][5]==Fc and fs[3][6]==Fx and lam==fs[4][7]*r3[7]%p
 assert all((sum(w*pow(h,j,p)*g for w,h,g in zip(r3,hs,fs[3]))-fit(3,[0]*j+lag(3)))%p==0 for j in range(3))
 def rank(A):
  a=[r[:]for r in A];i=0
  for j in range(len(a[0])):
   k=next((k for k in range(i,len(a))if a[k][j]),None)
   if k is None:continue
   a[i],a[k]=a[k],a[i];d=inv(a[i][j])
   for k in range(i+1,len(a)):
    vv=a[k][j]*d%p;a[k]=[(v-vv*y)%p for v,y in zip(a[k],a[i])]
   i+=1
  return i
 ss=[([1]*8,[1])];columns=[]
 for n in range(1,6):
  ss1=[]
  for v,f in ss:
   intf=[0]+[x*inv(i+1)%p for i,x in enumerate(f)];jmod=[(x-(f[i]if i<len(f)else 0))%p for i,x in enumerate(intf)];jmod[0]=(jmod[0]-ev(intf,-1))%p
   for w,fm in ((tap(v),jmod),([a*b%p for a,b in zip(hs,v)],[0]+f)):
    ss1.append((w,fm));columns.append([(a-ev(fm,h))%p for a,h in zip(w,hs)])
  ss=ss1
 assert rank([list(v)for v in zip(*columns)])==6
 print('literal place',p,q,z,'donors',u,v if type(v)==int else hs[2],'x,Fx,Fc',x,Fx,Fc,'rank of all 62 true compensated words on eight actual rows',6)
 return hs,N,r3,fs,lag,fit
if __name__=='__main__':
 for p,q,z in ((263,108,209),(457,314,102)):
  for sw in (False,True):read(p,q,z,sw)
