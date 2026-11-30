"""Independent direct fourth and fifth taps, all actual fourth-field components, at a third split prime."""
from fourth import exact
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly
P=12289
def sylv(f,e,m,n,K):
 # Fixed homogeneous grades even when a scalar specialization drops degree.
 fc=lambda f,i:f[i] if 0<=i<=f.degree() else K(0)
 rows=[[fc(f,m+i-j) for j in range(m+n)] for i in range(n)]
 rows+=[[fc(e,n+i-j) for j in range(m+n)] for i in range(m)]
 det=K(1)
 for i in range(m+n):
  ii=next((j for j in range(i,m+n) if not rows[j][i].is_zero()),None)
  if ii is None:return K(0)
  if i!=ii:rows[ii],rows[i]=rows[i],rows[ii];det=-det
  a=rows[i][i];det*=a
  for j in range(i+1,m+n):
   q=rows[j][i]/a
   for k in range(i+1,m+n):rows[j][k]-=q*rows[i][k]
 return det
def ips(X,vals):
 f=X*0;b=f+1
 for x,v in vals:
  f=f+b*((v-f(x))/b(x));b=b*(X-x)
 return f
def lanes(fr,vv):
 R=fmpz_mod_poly_ctx(P);x=R.gen();V=vv%P;A=2+V;B=2-V if fr=='star' else 3+2*V
 h=R([A*B,-A-B-A*B,1+(A+B)*pow(2,-1,P),-pow(3,-1,P)]).monic()
 fac=h.factor()[1];assert sum(w.degree()*e for w,e in fac)==3 and all(e==1 for w,e in fac)
 res=[]
 for w,e in fac:
  K=fq_default_ctx(P,1,'z') if w.degree()==1 else fq_default_ctx(modulus=w,var='z')
  s=K(-int(w[0])) if w.degree()==1 else K.gen()
  X=fq_default_poly_ctx(K).gen();A0=K(A%P);B0=K(B%P);m=K(0) if fr=='star' else K((1+3*V)%P)/2
  ha=(A0-1)/2;hb=(B0-1-m)/2
  E=lambda x:(x-A0)*(x-B0)
  assert not E(s).is_zero() and (A0*B0+(-A0-B0-A0*B0)*s+(1+(A0+B0)/2)*s*s-s**3/3).is_zero()
  def line(a,b):return ((B0-X)*a+(X-A0)*b)/(B0-A0)
  E1=line(K(1),(hb+m*ha)/hb);E2=line((A0**3+A0-1-A0**4/4)/ha,(B0**3+B0-1-m+m*A0**3-B0**4/4)/hb)
  m0=s-1;m1=s*s/2-s;a=(B0*m0-m1)/(B0-A0);b=m0-a;ra=a*ha+b*hb;rt=s**3-s**4/4+a*A0**3+b*B0**3
  tag=[]
  for i in range(25):
   Y=K(i)
   if E(Y).is_zero() or (Y-s).is_zero():continue
   ats=[]
   for f in (0,1):
    hh=K(f);m0=Y-1-2*hh;m1=Y*Y/2-Y-2*hh;m2=Y**3/3-Y*Y-4*hh/3
    ws=[(m2-(j+k)*m1+j*k*m0)/((i-j)*(i-k)) for i,j,k in ((A0,B0,s),(B0,s,A0),(s,A0,B0))]
    ats.append((hh+ws[0]*ha+ws[1]*hb-E1(Y)*hh,2*hh+Y**3-Y**4/4+ws[0]*A0**3+ws[1]*B0**3+ws[2]*s**3-E2(Y)*hh))
   tag.append((Y,E(Y),ats))
   if len(tag)==5:break
  assert len(tag)==5
  res.append((K,X,A0,B0,s,ha,hb,E(s),ra,rt,tag))
 return res,[w.degree() for w,e in fac]
def read(lane,ti):
 K,X,A,B,s,ha,hb,es,ra,rt,tag=lane;t=K(ti);U=t+1
 C=X**3-3*U*X*X/2+3*U*U*X/5-U**3/20;D4=X**4-2*U*X**3+9*U*U*X*X/7-2*U**3*X/7+U**4/70
 D=D4(s)
 if D.is_zero():return
 q,rem=divmod(D*C-C(s)*D4,X-s);assert rem.is_zero()
 def line(a,b):return ((B-X)*a+(X-A)*b)/(B-A)
 l=line(q(A)/ha,q(B)/hb);l4=line(D4(A)/ha,D4(B)/hb);tab=[[],[],[]]
 for Y,E,ys in tag:
  Ly=D4(Y);e=l4(Y);z0,z1=(D*ys[0][0]-ra*Ly)/es,(D*ys[0][1]-rt*Ly)/es
  E0=(D*ys[1][0]-ra*(Ly-e))/es-z0;E1=(D*ys[1][1]-rt*(Ly-e))/es-z1
  qs=(z0*E1-z1*E0)*es/(D*E*(Y-s))
  for lst,val in zip(tab,(qs,(l(Y)*z0+q(Y)*E0)/E,(l(Y)*z1+q(Y)*E1)/E)):lst.append((Y,val))
 f,g,h=[ips(X,data[:4]) for data in tab]
 assert f.degree()<=2 and g.degree()<=3 and h.degree()<=3 and all(poly(data[-1][0])==data[-1][1] for poly,data in zip((f,g,h),tab))
 # Explicit values, not quotient-ring substitution, reconstruct the genuine u reading.
 us=[K(i) for i in range(5)]
 huv=[(u,2*q(t-u)*l(t)-(1+2*u-u*u)*q(t)*l(t-u)) for u in us]
 H=ips(X,huv[:4]);assert H(us[4])==huv[4][1]
 phi=X**3-4*X*X-X+2
 return [int(z.norm()) for z in (sylv(f,g,2,3,K),sylv(f,h,2,3,K),sylv(g,h,3,3,K),sylv(phi,H,3,3,K))]
def dfs(fr):
 n0=exact(fr)[3];n=[nmod_poly([int(c)%P for c in z.coeffs()],P) for z in n0];assert [z.degree() for z in n]==[192,192,360,234]
 ls=[];spl=[]
 for v in (3100,-3100):
  x,y=lanes(fr,v);ls+=x;spl.append(y)
 scale=[None]*4;k=0
 for t in range(800):
  vs=[read(x,t) for x in ls]
  if None in vs:continue
  for j in range(4):
   y=1
   for a in vs:y=y*a[j]%P
   x=int(n[j](t))
   if scale[j] is None and x:scale[j]=y*pow(x,-1,P)%P;assert scale[j]
   if scale[j] is not None:assert y==(x*scale[j])%P,(fr,t,j,x,y,scale[j])
   else:assert not y
  k+=1
  if k==362:break
 assert k==362 and all(scale);print('direct trial fifth taps, all original marked fourth field components, 362 complete primitive simultaneous norm evaluations',fr,P,spl,scale,k,flush=True)
if __name__=='__main__':
 for fr in ('star','arithmetic'):dfs(fr)
