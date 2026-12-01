from literal import inputs,so,F
from flint import nmod_mpoly_ctx as MM
def rr(a,p,g):
 n,m,t=a.degrees();d=a.to_dict();return [[sum(int(d.get((i,j,k),0))*pow(g,i,p)for i in range(n+1))%p for j in range(m+1)]for k in range(t+1)]
def fdata(tab,p):return [F(x,p)for x in tab]
def top(a,n,p):return F([a[n-j][j]if 0<=n-j<len(a)and j<len(a[0])else 0 for j in range(n+1)],p)
def ev(t,b,r):
 a=F([],r.modulus())
 for q in reversed(t):a=(a*b+q)%r
 return a
def one(p,g,cs):
 s,h,w=[rr(a,p,g)for a in cs]
 ns,nh,nf=18,15,43;T1=top(s,ns,p);T2=top(h,nh,p);assert T1.degree()==ns or T2.degree()==nh;result=lambda a,b,m,n:int(a.resultant(b))*(pow(int(a.leading_coefficient()),n-b.degree(),p)if a.degree()==m else (-1)**(n*(m-a.degree()))*pow(int(b.leading_coefficient()),m-a.degree(),p))%p
 guard=result(T1,T2,ns,nh);assert guard
 K=MM.get(('s','p'),p);aa,bb=[K.from_dict({(j,k):v for k,l in enumerate(z)for j,v in enumerate(l)if v})for z in(s,h)];f=aa.resultant(bb,1);d0=f.to_dict();assert max(int(i)for i,j in d0)==270 and all(not j for i,j in d0);f=F([int(d0.get((i,0),0))for i in range(271)],p);assert f.degree()==270 and f.gcd(f.derivative()).is_one();f*=pow(int(f.leading_coefficient()),-1,p)
 a,b=fdata(s,p),fdata(h,p)
 while a and b:
  c=b[-1];q0,iv,_=c.xgcd(f);assert q0.is_one();b=[(z*iv)%f for z in b];x=a[:]
  while len(x)>=len(b):
   off=len(x)-len(b);t=x[-1]
   for i in range(len(b)-1):x[i+off]=(x[i+off]-t*b[i])%f
   x.pop()
  while x and x[-1].is_zero():x.pop()
  a,b=b,x
 assert len(a)==2;root=-a[0];res=ev(fdata(w,p),root,f);assert ev(fdata(s,p),root,f).is_zero() and ev(fdata(h,p),root,f).is_zero()
 norm=int(f.resultant(res))*pow(guard,nf,p)%p
 return norm,guard,f.degree(),root.degree()

if __name__=='__main__':
 cs=inputs();prints=[so.digest(t)for t in cs];assert prints==['35789363515af471cb659fc00596baaa2c3bf914711937938f5c98f8d11bef42','c5127a9ec6b5962064176d43267d8e0b680096b2a3fc657a6e9fcdd7c3bc1f5e','0d14a821f157583f435c000286661868e3e3d4951d803a5c1c1a5342152bb1c0'];print('literal signed factorial clock / even interpolation / actual fourth-tap hashes',*prints,flush=True)
 for p,g,r in [(1009,3,701),(1013,4,678)]:
  res,guard,n,m=one(p,g,cs);assert res==r
  print('full projective resultant at',p,g,'=',res,'; leading form resultant',guard,'; quotient degrees',n,m,flush=True)
