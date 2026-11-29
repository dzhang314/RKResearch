"""Independent direct finite reconstruction of every exceptional normalized fourth."""
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly
def interp(C,xs,vs):
 X=C.gen();f=C.zero();pad=C.one()
 for x,h in zip(xs,vs):f+=pad*((h-f(x))/pad(x));pad*=X-x
 return f
def det(K,A):
 r=K.one();n=len(A);z=K.zero()
 for j in range(n):
  p=next((k for k in range(j,n) if A[k][j]!=z),None)
  if p is None:return z
  if p!=j:A[j],A[p]=A[p],A[j];r=-r
  c=A[j][j];r*=c
  for k in range(j+1,n):
   u=A[k][j]/c
   for l in range(j+1,n):A[k][l]-=u*A[j][l]
 return r
def res(K,a,b,m,n):
 assert a.degree()<=m and b.degree()<=n
 cols=[[a[k-j] if j<=k<=j+m else K.zero() for k in range(m+n)] for j in range(n)]+[[b[k-j] if j<=k<=j+n else K.zero() for k in range(m+n)] for j in range(m)]
 return det(K,cols)
def front(K,C,v):
 X=C.gen();o=K.one();a=K(2+v);b=K(3+2*v);m=(1+3*K(v))/2;ha=(a-1)/2;hb=(b-1-m)/2
 H=(a*b-(a+b+a*b)*X+(1+(a+b)/2)*X*X-X**3/3)/(-4*o/3+2*(a+b)-2*a*b)
 line=lambda ca,cb:((b-X)*ca+(X-a)*cb)/(b-a)
 la=line(o,(hb+m*ha)/hb);lt=line((a**3+a-1-a**4/4)/ha,(b**3+b-1-m+m*a**3-b**4/4)/hb)
 def stage(s):
  h=H(s);e2=(s-a)*(s-b);m0=s-1-2*h;m1=s*s/2-s-2*h;al=(b*m0-m1)/(b-a);be=m0-al
  ra=(h+al*ha+be*hb-la(s)*h)/e2;rt=(s**3-s**4/4+2*h+al*a**3+be*b**3-lt(s)*h)/e2
  def tap(y,k):
   m0=y-1-2*k;m1=y*y/2-y-2*k;m2=y**3/3-y*y-4*k/3
   tt=[(m2-(b+c)*m1+b*c*m0)/((a-b)*(a-c)) for a,b,c in ((a,b,s),(b,s,a),(s,a,b))]
   c1=k+sum((q*w for q,w in zip(tt,(ha,hb,h))),0)-la(y)*k
   c2=y**3-y**4/4+2*k+sum((q*w**3 for q,w in zip(tt,(a,b,s))),0)-lt(y)*k
   return c1,c2
  return h,e2,ra,rt,tap
 return a,b,ha,hb,line,stage
def go(p,v):
 K0=fq_default_ctx(p,1,'z');C0=fq_default_poly_ctx(K0);A,B,ha,hb,_,step=front(K0,C0,v);ss=[];js=[]
 for j in range(8):
  s=K0(j)
  if s in (A,B):continue
  h,e2,ra,rt,tap=step(s);u=6+2*K0(v)-s;a0,t0=tap(u,K0.zero());a1,t1=tap(u,K0.one())
  ss.append(s);js.append(rt*(a1-a0)-ra*(t1-t0))
 j3=interp(C0,ss[:4],js[:4]);assert j3.degree()==3 and all(j3(s)==v0 for s,v0 in zip(ss,js))
 cc=nmod_poly([int(z) for z in j3.coeffs()],p);assert cc.gcd(cc.derivative())==1;total=0
 for fac,_ in cc.factor()[1]:
  n=fac.degree();K=fq_default_ctx(p,n,'z');C=fq_default_poly_ctx(K);X=C.gen();one=K.one();zero=K.zero()
  ss=C([K(int(z)) for z in fac.coeffs()]).roots();assert len(ss)==n;s=ss[0][0];a,b,ha,hb,line,step=front(K,C,v);hs,e2,ra,rt,tap=step(s);assert hs!=zero
  e3=(X-a)*(X-b)*(X-s);delta=(b-a)*e2*hs
  zA,zT=tap(X,zero);oA,oT=tap(X,one);ts=[];rows=[]
  for it in range(0,150):
   t=K(it)
   if t in (a,b,s,-one):continue
   S=X**3-3*(t+1)*X*X/2+3*(t+1)**2*X/5-(t+1)**3/20;L=X**4-2*(t+1)*X**3+9*(t+1)**2*X*X/7-2*(t+1)**3*X/7+(t+1)**4/70;vs=[a,b,s,t]
   if any(S(z)==zero for z in vs):continue
   ell=line(L(a)/ha,L(b)/hb);d=(L(s)-ell(s)*hs)/e2
   if d==zero:continue
   TT=interp(C,vs[:3],[S(a)/ha,S(b)/hb,S(s)/hs]);R3=interp(C,vs,[-TT(z)**2*L(z)/S(z) for z in vs])
   def ex(f,q):
    k,r=divmod(f,q);assert not r;return k
   U=ex(delta**2*S(t)*(TT*TT*L+S*R3),e3*(X-t))
   uA=d*zA-ra*L;uT=d*zT-rt*L;xA=d*(oA-zA)+ra*ell;xT=d*(oT-zT)+rt*ell
   Q=ex(uA*xT-uT*xA,e3*d)
   M=ex(delta*(TT*uA+S*xA),e3);MT=ex(delta*(TT*uT+S*xT),e3)
   rows.append([res(K,Q,M,2,3),res(K,Q,MT,2,3),res(K,Q,U,2,4)]);ts.append(t)
   if len(ts)==46:break
  assert len(ts)==46;parents=[]
  for i,d in enumerate((26,26,42)):
   f=interp(C,ts[:d+1],[r[i] for r in rows[:d+1]])
   assert all(f(t)==r[i] for t,r in zip(ts,rows));parents.append(f)
  assert parents[0].gcd(parents[1]).gcd(parents[2]).degree()==0
  print('independent complete fixed fourth, fifth unrestricted',p,v,'Frobenius degree',n,'three t degrees',[x.degree() for x in parents],'joint gcd 1',flush=True);total+=n
 assert total==3
if __name__=='__main__':
 for v in (952,3001-952):go(3001,v)
