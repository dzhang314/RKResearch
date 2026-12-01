"""Direct integral specializations: Gaussian third and true colliding ends."""
from fibres import *
def rel():
 A=ZZ.get(('w','x'));w,x=A.gens();mw=w**3-12*w*w+12*w+32
 mx=x**4-140*x**3+90*70*x*x-20*70**2*x+70**3
 return A,w,x,mw,mx
def restrict(f):
 A,w,x,mw,mx=rel();B=ZZ.get(('g','u','v'));a,u,v=B.gens();z=f.compose(a,u+v,u*v);dg,du,dv=z.degrees();dg=int(dg);du=int(du);dv=int(dv)
 W=Z([32,12,-12,1]);X=Z([70**3,-20*70**2,90*70,-140,1]);zz=Z([0,1]);wp=[(zz**i)%W for i in range(du+1)];sp=[((2+zz)**i)%W for i in range(dg+1)];xs=[list(map(int,zz**i%X))for i in range(dg+1)];pre=[[list(map(int,(sp[dg-i]*wp[j])%W*(2**i*70**(dg-i)*4**(du-j))))for j in range(du+1)]for i in range(dg+1)];co=[[[0]*4 for j in range(3)] for k in range(dv+1)];data=z.to_dict()
 for(i,j,k),t in data.items():
  i,j,k=map(int,(i,j,k));t=int(t);p=pre[i][j];a=xs[i];b=co[k]
  for l,s in enumerate(p):
   ww=t*s
   for m,r in enumerate(a):b[l][m]+=ww*r
 v=[A.from_dict({(l,m):h for l,b in enumerate(a)for m,h in enumerate(b)if h})for a in co];return trim(v)
def gaussian(W):
 # w=4u, x=70 gamma(1+2u); the two monic integer moduli are independent.
 out=[restrict(z)for _,z in W[:4]];assert len(out[0])==19 and all(not t for t in out[1:])
 print('original cubic x quartic field: S has degree 18 in opposite ratio; G,H-,H+ identically zero; monic degrees 3,4',flush=True)
def collision(W):
 G,E=W[1][1],W[4][1]
 def line(t):
  X=ZZ.get(('g','r'));gt,r=X.gens();return t.compose(gt,2*r,r*r)
 GG=line(G);EE=line(E);arr=[a for a,m in GG.factor()[1]if a.degrees()==(5,8)and m==1];assert len(arr)==1;A=arr[0];B,rx=divmod(GG,A);D,ry=divmod(EE,A*A);assert rx.is_zero()and ry.is_zero()
 # If e=r²-pi, K|e=0 is the minus pi derivative.
 K=line(-E.derivative(2));print('saturated collision identity on gamma,r: exact G=A B, E=A^2 D; degrees A,B,K(e=0)',A.degrees(),B.degrees(),K.degrees(),flush=True)
 return A,B,K
def at2(X,g,r,K):
 a=X.to_dict();gs=[g**i for i in range(X.degrees()[0]+1)];rs=[r**i for i in range(X.degrees()[1]+1)]
 return sum((gs[i]*rs[j]*int(z)for(i,j),z in a.items()),K(0))
def cfield(h,K,g,P,y,b,rev,cdata):
 assert y.degree()==1 and len(b)==2 and b[-1].is_one();w=-y[0];t=-b[0](w);s,pi=(t,w)if rev else(w,t);r=s/2;assert r*r==pi;A,B,Q=map(lambda t:at2(t,g,r,K),cdata)
 assert A.is_zero()and not B.is_zero()and not Q.is_zero()
 print('complete colliding classes, unit product B²K at the only actual residue pair',h.degree(),list(map(int,(B*B*Q).to_list())),flush=True)
def inffield(W,h,K,g):
 pw=[g**i for i in range(90)];P=KP(K);rs=[]
 for nm,t in W:
  d=t.to_dict();m=max(k for i,j,k in d);n=max(j for i,j,k in d if k==m);v=[K(0)]*(n+1)
  for(i,j,k),c in d.items():
   if k==m:v[int(j)]+=pw[int(i)]*int(c)
  rs.append(P(v))
 s=rs[1];assert s.degree()==1;v=-s[0]/s[1];cut=rs[4](v);assert not cut.is_zero()
 print('degree seven only at [sigma:pi:z]=[0:1:0]; authentic pi-leading G slope unit, E value',list(map(int,cut.to_list())),flush=True)
def gaussianfield(W,h,K,g,P,y,b,rev):
 j=P.gen();go=lambda x:70*x**4-140*x**3+90*x*x-20*x+1;ft=4*j**3-12*j*j+3*j+2
 f=ft.gcd(go((1+2*j)*g));assert f.degree()==1;u=-f[0];x=g*(1+2*u);assert not u.is_zero()and not(1+2*u).is_zero()and not ft.derivative()(u).is_zero()and not(280*x**3-420*x*x+180*x-20).is_zero()
 G=[g**i for i in range(85)];s=(u+j);pi=u*j;sp=[s**i for i in range(19)];pp=[pi**i for i in range(19)]
 w=defaultdict(lambda:K(0))
 for(i,k,l),v in W[0][1].to_dict().items():w[k,l]+=G[int(i)]*int(v)
 S=sum((c*sp[int(i)]*pp[int(k)]for(i,k),c in w.items()),P.zero());assert S.degree()==18 and S.gcd(S.derivative()).is_one()
 first,other=(pi,s)if rev else(s,pi);assert y.compose(first).monic()==S.monic()and len(b)==2 and b[1].is_one();assert((b[0].compose(first)+other)%S).is_zero()
 # All 18 distinct pairs, each checked for rank three. The degree-18 algebra need not be a field.
 a=j%y;q=-b[0]%y;sh,ph=(q,a)if rev else(a,q);sp=[(sh**i)%y for i in range(46)];pp=[(ph**i)%y for i in range(46)]
 def derivative(D,t,s,p0):
  raw=defaultdict(list)
  for(i,k,l),w in D.items():
   i,k,l=map(int,(i,k,l))
   if i>=t and k>=s and l>=p0:raw[k-s,l-p0].append((i-t,int(w)*(i if t else 1)*(k if s else 1)*(l if p0 else 1)))
  rr=P.zero()
  for (k,l),s0 in raw.items():
   z=[0]*(max(i for i,w in s0)+1)
   for i,w in s0:z[i]=w%p
   t0=F(z,p)%h;v=sum((G[i]*int(c)for i,c in enumerate(t0)),K(0));rr+=((sp[k]*pp[l])%y)*v
  return rr%y
 rows=[];rem=y
 for nm,T in W[:4]:
  dp=T.to_dict();v=[derivative(dp,*f)for f in((1,0,0),(0,1,0),(0,0,1))]
  for a,b in combinations(rows,2):
   det=sum((v[i]*(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])for i in range(3)),P.zero());rem=rem.gcd(det)
  rows.append(v)
 assert rem.is_one();print('complete Gaussian-j field all 18 lifts, opposite-ratio degree, residual singular-pair count',S.degree(),rem.degree(),flush=True)
 C=ZZ.get(('g','s'));g0,a=C.gens();t=(4*a**3-12*a*a+3*a+2).resultant(go(g0*(1+2*a)),1);t=Z([int(t.to_dict().get((i,0),0))for i in range(t.degrees()[0]+1)]);t=t//t.content();z=F(list(map(int,t)),p);assert z.degree()==12 and z*pow(int(z.leading_coefficient()),-1,p)==h
 print('complete original primitive Gaussian-j gamma resultant',list(map(int,t)),flush=True)
