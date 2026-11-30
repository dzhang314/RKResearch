"""No imported determinant or head model: solve literal taps then test six undivided ordinary rows."""
from flint import fmpz_mpoly_ctx, fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_poly
from pathlib import Path
import sys,itertools
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed'))
# Use only embeddings/factor enumeration in this shared helper, not ordinal or Legendre formulas.
from zero_local import factors,extend
def intnorm(fr):
 ring=fmpz_mpoly_ctx.get(('g','z','u'));g,z,u=ring.gens();A=2+z;B=2-z if fr=='star' else 3+2*z;m2=0 if fr=='star' else 1+3*z
 E=z*z-2;F=u**3-4*u*u-u+2;S=lambda Z:70*Z**4-140*Z**3+90*Z*Z-20*Z+1
 a=(2*(A-1)*S(B*g)-(2*B-2-m2)*S(A*g))%E;h=(2*S((1+u)*g)-(1+2*u-u*u)*S(g))%F
 R=(a.resultant(h,0)%E)%F;Z=R.resultant(E,1)%F;N=Z.resultant(F,2);assert len(N.to_dict())==1;v=int(N.to_dict()[(0,0,0)]);assert v
 print('exact integral norm of the fixed pure-profile head/tail quartic resultant',fr,v,flush=True)
def prod(vs,o):
 for v in vs:o*=v
 return o
def lag(X,xs,ys):
 V=0*X;E=V+1
 for x,y in zip(xs,ys):V+=E*(y-V(x))/E(x);E*=X-x
 return V
def L(x):return x**4-2*x**3+9*x*x/7-2*x/7+(1+0*x)/70
def L5(x):
 C=x**3-3*x*x/2+3*x/5-(1+0*x)/20
 return (x-(1+0*x)/2)*L(x)-4*C/63
def head(K,fr,v):
 A=2+2*K(v);B=2-2*K(v) if fr=='star' else 3+4*K(v);m=K(0) if fr=='star' else (1+6*K(v))/2
 return A,B,m,(A-1)/2,(B-1-m)/2
def det(K,M):
 D=K(1);M=[l[:] for l in M];n=len(M)
 for i in range(n):
  rows=[j for j in range(i,n) if not M[j][i].is_zero()]
  if not rows:return K(0)
  j=rows[0]
  if j!=i:M[i],M[j]=M[j],M[i];D=-D
  d=M[i][i];D*=d
  for j in range(i+1,n):
   a=M[j][i]/d;M[j]=[v-a*w for v,w in zip(M[j],M[i])]
 return D
def run(p,v,u,fr):
 R=fq_default_ctx(p,1);P=fq_default_poly_ctx(R);g=P.gen();A,B,m,ha,hb=head(R,fr,v)
 def q(g,Z,A,B,ha,hb):return (g*B-Z)*L(g*A)/ha+(Z-g*A)*L(g*B)/hb
 t=1-g;c=t-u*g;f=2*L(c)*q(g,t,A,B,ha,hb)-(1+2*u-u*u)*L(t)*q(g,c,A,B,ha,hb);assert f.degree()==9
 f=nmod_poly([int(c) for c in f.coeffs()],p);n=0
 for f1,e in factors(f):
  assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f1.coeffs()))));W=fq_default_poly_ctx(K);G=K.gen() if f1.degree()>1 else K(-int(f1[0]));X=W.gen();A,B,m,ha,hb=head(K,fr,v);Q=q(G,X,A,B,ha,hb);de=G*(B-A)
  def amps(z,h):return [(z-1)-2*h,z*z/2-z-2*h,z**3/3-z*z-4*h/3]
  def residual(z,h):
   r,l,s=amps(z,h);return s-(A+B)*l+A*B*r
  ru=residual(X,K(0));slope=residual(X,K(1))-ru;assert slope.degree()==0 and not slope[0].is_zero();H=-ru/slope[0];D,rem=divmod(de*L(G*X)-Q(G*X)*H,(X-A)*(X-B));assert rem.is_zero() and D.degree()==2
  for h,e1 in factors(D):
   assert e1==1;U,V,ii,s=extend(K,W,h);G0,A1,B1,m0,h1,h2=map(ii,(G,A,B,m,ha,hb));Q0=V([ii(c) for c in Q.coeffs()]);hs=V([ii(c) for c in H.coeffs()])(s);delta=ii(de);Y=V.gen()
   def read(i,hi,den,ns,hs):
    mom=[(i-1)*den-2*hi,(i*i/2-i)*den-2*hi,(i**3/3-i*i)*den-4*hi/3];aa=U(0);tt=U(0);x=Y
    for j,node in enumerate(ns):
     ip=prod([(x-c)/(node-c) for k,c in enumerate(ns) if k!=j],V.one());wj=sum((ip[l]*mom[l] for l in range(len(ns))),U(0));aa+=wj*hs[j];tt+=wj*node**3
    return hi,i*hi,hi+aa,(i**3-i**4/4)*den+2*hi+tt
   rows=[read(A1,h1,U(1),[],[]),read(B1,h2,U(1),[A1],[h1]),read(s,hs,U(1),[A1,B1],[h1,h2])];pts=[]
   # Directly evaluate the grade-bound polynomial after its three actual pads at seven ordinary trial clocks.
   for k in range(15):
    y=U(k);pad=(y-A1)*(y-B1)*(y-s)
    if pad.is_zero():continue
    rr=read(y,delta*L(G0*y),Q0(G0*y),[A1,B1,s],[h1,h2,hs]);pts.append((y,det(U,rows+[rr])/pad))
    if len(pts)==7:break
   J=lag(Y,[a for a,b in pts[:3]],[b for a,b in pts[:3]]);assert J.degree()==2 and all(J(a)==b for a,b in pts[3:])
   for j,e2 in factors(J):
    assert e2==1;K2,S,jj,y=extend(U,V,j);r=jj(G0);q2=S([jj(k) for k in Q0.coeffs()]);xs=[r*jj(A1),r*jj(B1),r*jj(s),r*y,1-r-r*u,1-r];M=[[L(z)*z**k for k in range(5)]+[q2(z)**2*L5(z)] for z in xs]
    assert not det(K2,M).is_zero();n+=f1.degree()*h.degree()*j.degree()
 assert n==36
 print('independent six ordinary-site row determinant, no nodal divisions',fr,p,v,u,'weighted fifth count',n,flush=True)
if __name__=='__main__':
 for fr in ('star','arithmetic'):intnorm(fr)
 for p,v,u in ((1783,79,191),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for w in (v,p-v):run(p,w,u,fr)
