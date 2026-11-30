"""Independent finite-field reconstruction, with a 15-variable strict-tap interpolation in place of the 37x37 determinant."""
from source import extend,factors
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_poly
import itertools
def solve(K,a,y):
 M=[r[:]+[v] for r,v in zip(a,y)];n=len(M);assert all(len(z)==n+1 for z in M)
 for j in range(n):
  jj=next(i for i in range(j,n) if not M[i][j].is_zero());M[j],M[jj]=M[jj],M[j];v=M[j][j];M[j]=[e/v for e in M[j]]
  for i in range(n):
   if i==j:continue
   v=M[i][j]
   if not v.is_zero():M[i]=[m-v*q for m,q in zip(M[i],M[j])]
 return [r[-1] for r in M]
def ips(X,pairs):
 f=0*X;g=f+1
 for i,y in pairs:f+=g*(y-f(i))/g(i);g*=X-i
 return f
def polynomial(X):return X**4-2*X**3+9*X**2/7-2*X/7+(0*X+1)/70
def nextleg(X):return (X-(0*X+1)/2)*polynomial(X)-4*(X**3-3*X**2/2+3*X/5-(0*X+1)/20)/63
def basecurve(p,vt,vu,fr):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);g=W.gen();A=K(2+2*vt);B=K(2-2*vt if fr=='star' else 3+4*vt);m=K(0) if fr=='star' else K(1+6*vt)/2;ha=(A-1)/2;hb=(B-1-m)/2;x=1-g;c=x-g*vu;Q=lambda z:((g*B-z)*polynomial(g*A)/ha+(z-g*A)*polynomial(g*B)/hb)
 F=2*polynomial(c)*Q(x)-(1+2*vu-vu**2)*polynomial(x)*Q(c);assert F.degree()==9
 return nmod_poly([int(z) for z in F.coeffs()],p)
def field(X,pegs,vals):
 f=0*X;g=f+1
 for s,v in zip(pegs,vals):f+=g*(v-f(s))/g(s);g*=X-s
 return f
def fit(U,G,X,h,rho,Qh):
 o=U(1);zero=U(0);inds=(1,2,3,4,5,6,8,9);b=[zero]*10;ys=solve(U,[[X[i]**k for i in inds] for k in range(8)],[G**(-k)/(k+1) for k in range(8)])
 for key,bi in zip(inds,ys):b[key]=bi;assert not bi.is_zero()
 def v(i):return (G*X[i]-rho)*Qh(G*X[i])/prod(o,[X[i]-X[j] for j in range(1,10) if j!=i])
 w=[zero]+[-b[9]*v(i)/v(9) for i in range(1,10)];assert sum(w,zero).is_zero() and not w[7].is_zero()
 k=-w[8]/b[8];n=15;R=fq_default_poly_ctx(U);x=R.gen()
 pars=[(i,j) for i in range(1,10) for j in range(4,i)];assert len(pars)==n
 A=[[zero for _ in range(10)] for i in range(10)];sh=[[[zero for _ in range(10)] for i in range(10)] for p in pars]
 for i in range(10):
  A[i][i]=o
  if i==0:continue
  A[i][0]=2*h[i];P=list(range(1,min(4,i)))
  mom=(X[i]-1-2*h[i],X[i]**2/2-X[i]-2*h[i],X[i]**3/3-X[i]**2-4*h[i]/3)
  for j in P:
   card=prod(R.one(),[(x-X[l])/(X[j]-X[l]) for l in P if l!=j])
   A[i][j]=sum((card[k]*mom[k] for k in range(len(P))),zero)
   for pi,(r,k0) in enumerate(pars):
    if r==i:sh[pi][i][j]=-card(X[k0])
 for rr,(i,j) in enumerate(pars):sh[rr][i][j]=o
 def rows(M):
  xy=[sum((b[i]*M[i][j] for i in range(10)),zero) for j in range(10)];du=[v-b[j]*(1/G-X[j]) for j,v in enumerate(xy)]
  wc=[sum((b[i]*(2*X[i]-1/G)*M[i][j] for i in range(10)),zero)-b[j]*(1/G-X[j])*X[j]-w[j] for j in range(10)]
  wa=[sum((w[i]*M[i][j] for i in range(10)),zero)-w[j]+w[j]*(X[j]-X[9])/k for j in range(10)]
  gr=[sum((b[i]*X[i]**a*M[i][j]*X[j]**l for i in range(10) for j in range(i+1)),zero)-G**(-a-l-1)/((l+1)*(a+l+2)) for a,l in ((2,3),(2,4),(3,3))]
  return du[1:6]+wc[1:5]+wa[1:4]+gr
 y0=rows(A);ys=[rows([[A[i][j]+r[i][j] for j in range(10)] for i in range(10)]) for r in sh];mat=[[r[i]-y0[i] for r in ys] for i in range(15)];p=solve(U,mat,[-v for v in y0]);F=[[A[i][j]+sum((v*R0[i][j] for v,R0 in zip(p,sh)),zero) for j in range(10)] for i in range(10)]
 assert all(c.is_zero() for c in rows(F));V=[sum((F[i][j]*X[j]**3 for j in range(i+1)),zero) for i in range(10)];res=sum((b[i]*h[i]*V[i] for i in range(10)),zero);assert not res.is_zero();return res
def prod(a,vs):
 for x in vs:a*=x
 return a
def run(fr,p,vt,vu):
 F=basecurve(p,vt,vu,fr);n=0
 for f,mul in factors(F):
  K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);G=K.gen() if f.degree()>1 else K(-int(f[0]));A=K(2+2*vt);B=K(2-2*vt if fr=='star' else 3+4*vt);m=K(0) if fr=='star' else K(1+6*vt)/2;ha=(A-1)/2;hb=(B-1-m)/2;x=P.gen();DT=G*(B-A);Q=(G*B-x)*polynomial(G*A)/ha+(x-G*A)*polynomial(G*B)/hb
  H=(A*B-(A+B+A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/(-K(4)/3+2*(A+B)-2*A*B);sf,rr=divmod(DT*polynomial(G*x)-Q(G*x)*H,(x-A)*(x-B));assert rr.is_zero() and sf.degree()==2
  for hh,e in factors(sf):
   U,V,ip,s=extend(K,P,hh);g,A1,B1,M,h1,h2,delta=map(ip,(G,A,B,m,ha,hb,DT));Q1=V([ip(z) for z in Q.coeffs()]);H0=V([ip(z) for z in H.coeffs()])(s);xp=V.gen();t=1-g;c=t-g*vu;d=t-2*g*vu;pegs=[t,g*s,g*A1,c,g*B1]
   w1=h2+M*h1;tA=A1**3+A1-1-A1**4/4;tB=B1**3+B1-1-M+M*A1**3-B1**4/4
   def fill(i,h,dn,ns,hs):
    W=V.gen();aa=U(0);bb=U(0);mom=[(i-1)*dn-2*h,(i*i/2-i)*dn-2*h,(i**3/3-i*i)*dn-4*h/3]
    for j,node in enumerate(ns):
     row=prod(V.one(),[(W-n)/(node-n) for j2,n in enumerate(ns) if j2!=j]);a=sum((r*v for r,v in zip(row.coeffs(),mom)),U(0));aa+=a*hs[j];bb+=a*node**3
    ell=lambda a,b:((B1-i)*a/h1+(i-A1)*b/h2)/(B1-A1)
    return h+aa-ell(h1,w1)*h,2*h+(i**3-i**4/4)*dn+bb-ell(tA,tB)*h
   a1,a2=fill(s,H0,U(1),[A1,B1],[h1,h2]);ss=[]
   for j in range(15):
    z=U(j);den=(z-A1)*(z-B1)*(z-s)
    if den.is_zero():continue
    v1,v2=fill(z,delta*polynomial(g*z),Q1(g*z),[A1,B1,s],[h1,h2,H0]);ss.append((z,(v1*a2-v2*a1)/den))
    if len(ss)==4:break
   J=ips(xp,ss[:3]);assert J.degree()==2 and J(ss[-1][0])==ss[-1][1]
   E=prod(V.one(),[xp-v for v in pegs]);D=[]
   for rho in (0,1):
    Qx=(xp-rho)*Q1**2*nextleg(xp);R=field(xp,pegs,[-Qx(k)/polynomial(k) for k in pegs]);Z,rr=divmod(Qx+polynomial(xp)*R,E);assert rr.is_zero();D.append(Z(g*xp))
   for fj,e0 in factors(J):
    K2,P2,jp,Y=extend(U,V,fj);eK=lambda w:P2([jp(c) for c in w.coeffs()]);D0=eK(D[0]);DD=eK(D[1]-D[0]);rho=-D0(Y)/DD(Y);L,rr=divmod(D0+rho*DD,P2.gen()-Y);assert rr.is_zero() and L.degree()==2
    for j,e1 in factors(L):
     E,R,sp,z=extend(K2,P2,j);z1=-sp(L[1]/L[2])-z;up=lambda a:sp(jp(a));G0=up(g);xv=[E(1),up(A1),up(B1),up(s),sp(Y),z,z1,up(d)/G0,up(c)/G0,up(t)/G0];Q2=R([up(t) for t in Q1.coeffs()]);hv=[E(0)]+[up(delta)*polynomial(G0*a)/Q2(G0*a) for a in xv[1:]];fit(E,G0,xv,hv,sp(rho),Q2);n+=f.degree()*hh.degree()*fj.degree()*j.degree()
 assert n==72;print('independent five-peg Newton cofactor, actual fifth residual and 15 literal free taps; nonzero genuine b h A c^3 on every fitted tableau',fr,p,vt,vu,n,flush=True)
if __name__=='__main__':
 for p,vt,vu in ((1783,79,191),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for v in (vt,-vt):run(fr,p,v,vu)
