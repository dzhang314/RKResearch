from jets import *
def genK(f,k):
 M=ZZ.get(('x','r'));x,r=M.gens();a=sum(int(c)*r**i for i,c in enumerate(f));b=k*(x-r)**2+k*(x-r)+1;raw=a.resultant(b,1);h=Z([int(raw.to_dict().get((i,0),0))for i in range(raw.degrees()[0]+1)]);h=h//h.content();assert len(h.factor()[1])==1 and h.degree()==2*f.degree()
 K=NF(h);X=Q([0,1]);A=[Q([int(c)])for c in f];B=[(k*X*X+k*X+1)%K.f,-2*k*X-k,Q([k])];C=K.gcd(A,B);assert len(C)==2 and C[1].is_one();r=-C[0];d=X-r;rho=K.m(r,d);hf=F(list(map(int,h)),p);assert hf.degree()==h.degree()and hf.gcd(hf.derivative()).is_one();return K,r,d,rho
def readz(K,r,y,n):
 r2=K.m(r,r);M=lambda a,b:K.m(Q(a),b)if isinstance(a,int)else K.m(a,b)
 if n==2:return [K.m((7+56*r)/22,y)+(6-7*r)/22,K.m((15+32*r)/22,y)]
 return [-K.m((250*r2+115-991*r)/262,y),-K.m((274*r2+147-1105*r)/262,y)+(12-10*r+9*r2)/262]
def convert(x,r,K):
 a=z0
 for k in reversed(list(x)):a=K.m(a,r)+k
 return a
def evalpol(c,a,b,K):
 m=max(sum(k)for k in c);aa=K.mon(a,0,m);bb=K.mon(b,0,m);return sum((K.m(v,K.m(aa[j],bb[k]))for(i,j,k),v in c.items()),z0)
def normal(K,dt):
 gr=groups(dt)
 for n,(k,h)in gr.items():
  if k==0:
   v=h[0,0,0];c0=F(list(map(int,v.numer())),p);m=F(list(map(int,K.f.numer())),p);assert int(v.denom())%p
   if not c0.gcd(m).degree():return 'nonzero constant'
 return None
def getp(d,f,B0):
 dg=max(i for i,j,k in d);q=Q(f);a={}
 for (i,j,k),v in d.items():
  t=int(dg-i);j,k=int(j),int(k)
  if t+k<=B0:a.setdefault((t,k),{})[j]=int(v)
 out={}
 for(t,k),L in a.items():
  for e in range(B0-t-k+1):
   r=Q([L.get(i,0)*comb(i,e)for i in range(e,max(L)+1)])%q
   if not r.is_zero():out[t,k,e]=r
 return out
