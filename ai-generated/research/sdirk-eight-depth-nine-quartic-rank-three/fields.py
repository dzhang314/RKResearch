"""All remaining gamma components, both ordered-root orientations, and the actual two-local-fourth fit."""
from sources import *
from flint import fq_default_ctx as FF,fq_default_poly_ctx as FK,fmpz_mod_poly_ctx as PC
def outer(m,w,p):
 c,z=conv(m,p,2),conv(w,p,2);assert c.degrees()==m.degrees() and z.degrees()==w.degrees();h=c.resultant(z,1);cf=h.to_dict();return F([int(cf.get((i,0),0))for i in range(h.degrees()[0]+1)],p)
def division(z,f):
 a,b=divmod(z,f);assert b.is_zero();return a
def diagonal(p,M,W):
 rs=[outer(M,w,p)for w in W];x=F([0,1],p);s=6*x-1
 def ord1(z,h):
  i=0
  while (z%h).is_zero():z=division(z,h);i+=1
  return i,z
 orders=[(ord1(z,x)[0],ord1(z,s)[0])for z in rs];a=division(division(rs[0],x**618),s);b=division(rs[1],s)
 assert rs[0].degree()==16188 and a.degree()==15569 and a[0] and min(y for t,y in orders)==1
 d=a.gcd(b);assert d.degree()==1871 and d.gcd(d.derivative()).is_one() and d(0)and d(pow(6,-1,p))
 print(p,'raw degrees',[q.degree()for q in rs],'orders (origin, one sixth)',orders,'first strict degree, leading and constant',a.degree(),int(a.leading_coefficient()),int(a[0]),'full divided gcd',d.degree(),flush=True)
 return d
def staged(arr,k):
 gg={}
 for inds,w in arr.to_dict().items():
  i=int(inds[0]);key=tuple(map(int,inds[1:]))if k else int(inds[1]);gg.setdefault(key,{})[i]=int(w)
 return {q:[h.get(i,0)for i in range(max(h)+1)]for q,h in gg.items()}
def openfield(ph,p):
 return FF(modulus=PC(p)(list(map(int,ph))),var='g')if ph.degree()>1 else FF(p,1)
def image(K,phi,p,c):return K(list(map(int,F(list(map(int,c)),p)%phi)))
def coord(K,phi,p):return K.gen()if phi.degree()>1 else K(-int(phi[0])*pow(int(phi[1]),-1,p)%p)
def ratios(p,E,S,M,W,d):
 tw=[staged(w,False)for w in(M,*W)];te=[staged(z,True)for z in [*E,S]];bounds=[5,5,6,6,18];parts=sorted(d.factor()[1],key=lambda z:(z[0].degree(),list(map(int,z[0]))));out=[]
 for ph,mul in parts:
  assert mul==1;K=openfield(ph,p);P=FK(K);g=coord(K,ph,p)
  ev=lambda v:image(K,ph,p,v);cb=[P([ev(v.get(j,[0]))for j in range(max(v)+1)])for v in tw];assert [z.degree()for z in cb]==[28,144,126]
  h=reduce(lambda x,y:x.gcd(y),cb);assert h.degree()==1;sig=-h[0]/h[1];pol=[]
  for ff in te:
   L=max(q[1]for q in ff);pows=[sig**i for i in range(max(q[0]for q in ff)+1)];pol.append(P([sum((ev(q)*pows[i]for(i,k),q in ff.items()if k==j),K(0))for j in range(L+1)]))
  assert [w.degree()for w in pol]==bounds;h=reduce(lambda x,y:x.gcd(y),pol);assert h.degree()==1;pi=-h[0]/h[1];out.append((ph,K,g,sig,pi))
 return out
class PairRing:
 def __init__(self,K,s,p):self.K=K;self.s=s;self.p=p;self.z=K(0)
 def __call__(self,a,b=None):
  if isinstance(a,Pair):return a
  cv=lambda q:q if hasattr(q,"to_list")else self.K(q)
  return Pair(self,cv(a),self.z if b is None else cv(b))
class Pair:
 def __init__(self,R,a,b):self.R=R;self.a=a;self.b=b
 def __add__(self,y):
  y=self.R(y);return self.R(self.a+y.a,self.b+y.b)
 __radd__=__add__
 def __neg__(self):return self.R(-self.a,-self.b)
 def __sub__(self,y):return self+(-self.R(y))
 def __rsub__(self,y):return self.R(y)-self
 def __mul__(self,y):
  y=self.R(y);t=self.b*y.b;return self.R(self.a*y.a-self.R.p*t,self.a*y.b+self.b*y.a+self.R.s*t)
 __rmul__=__mul__
 def __pow__(self,k):
  if k<0:return self.inv()**(-k)
  r=self.R(1);t=self
  while k:
   if k%2:r=r*t
   t=t*t;k//=2
  return r
 def cnj(self):return self.R(self.a+self.R.s*self.b,-self.b)
 def nr(self):return self.a*(self.a+self.R.s*self.b)+self.R.p*self.b*self.b
 def unit(self):return not self.nr().is_zero()
 def inv(self):
  d=self.nr()
  if d.is_zero():raise ZeroDivisionError('fit pole')
  t=self.cnj();return self.R(t.a/d,t.b/d)
 def __truediv__(self,y):return self*self.R(y).inv()
 def __rtruediv__(self,y):return self.inv()*self.R(y)
 def is_zero(self):return self.a.is_zero()and self.b.is_zero()
def cubic(g,s,x,rev):
 be=1+2*s-s*s;k=4*s-be*(2-s);j=4*s**3-12*s*s+3*s+2;vals=[s.R(1),be,-be*j/k];site=[1+i*s for i in range(3)];leg=lambda w:70*w**4-140*w**3+90*w*w-20*w+1
 def fit(v):return [sum((v[i]*(1,-2,1)[i]*[site[(i+1)%3]*site[(i+2)%3],-site[(i+1)%3]-site[(i+2)%3],1][k]for i in range(3)),s.R(0))/(2*s*s)for k in range(3)]
 D=fit(vals);P=fit([leg(g*y)/z for y,z in zip(site,vals)]);ev=lambda row,w:sum((b*w**k for k,b in enumerate(row)),s.R(0))
 V=(x-1)/be-D[1]/2-D[2]*(1+x+(x-1)/be)/3;U=ev([s.R(0)]+[z/(i+1)for i,z in enumerate(D)],x)-ev(D,x)
 if not prod((x-y for y in site),start=s.R(1)).unit()or not V.unit()or not U.unit():raise Exception('own fourth or its slope')
 q=U/V;B=(leg(g*x)-q*ev(P,x))/(q*(q-ev(D,x)))
 if not B.unit():raise Exception('B zero')
 return B,lambda w:ev(P,(1-w if rev else w)/g)-B*ev(D,(1-w if rev else w)/g)
def reconstruct(p,d,parts):
 arr=[]
 for ph,K,g,sig,pi in parts:
  R=PairRing(K,sig,pi);u=R(K(0),K(1));v=R(sig)-u;gg=R(g);guards=[gg,u-v]
  for s in(u,v):
   be=1+2*s-s*s;k=4*s-be*(2-s);j=4*s**3-12*s*s+3*s+2;guards.extend([s,s-1,s-2,be,k,j])
  assert all(z.unit()for z in guards);co,J=X.V.q.m.core(gg,u,v);assert co[0].unit();a=co[1]/co[0];h=co[2]/co[0];assert all((r[0]+r[1]*a+r[2]*h+r[3]*a*h).is_zero()for r in J)
  bf,af=cubic(gg,u,a/gg,False);br,ar=cubic(gg,v,h/gg,True);cuts=[bf*ar(t)**2-br*af(t)**2 for t in(0,1,-1,2,3)];assert all(q.unit()for q in cuts);arr.append((ph,cuts[0].nr(),sig,pi))
 def crt(col):
  z=F([],p)
  for row in arr:
   f=row[0];q=division(d,f);one,a,b=q.xgcd(f);assert one.is_one();z+=q*((a*F(list(map(int,row[col].to_list())),p))%f)
  return z%d
 out=[crt(k)for k in(1,2,3)];assert out[0].gcd(d).is_one()
 print(p,'full residual degrees',[f.degree()for f,*_ in arr],'; each sigma/pi degree one, remaining input degrees intact, both ordered fourths and all five fit tests give units',flush=True)
 return {'p':p,'d':list(map(int,d)),'w':list(map(int,out[0])),'s':list(map(int,out[1])),'r':list(map(int,out[2]))}
