"""Small exact finite-field linear algebra for both the original and independent end tests."""
from flint import fq_default_poly_ctx as FP,nmod_poly,fq_default_ctx as FC,fmpz_mod_poly_ctx as MP,fmpz
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from residue_tools import extend
sys.path.append(str(Path(__file__).resolve().parents[1]/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import assemble,TR

def check(p,v,u):assert fmpz(p).is_prime() and (2*v*v-1)%p==(u**3-4*u*u-u+2)%p==0 and 4*v%p and (3*u*u-8*u-1)%p
def field(f,p):
 k=FC(modulus=MP(p)(list(map(int,f.coeffs()))));return k,FP(k),k.gen() if f.degree()>1 else k(-int(f[0]))
def res(f,g,K):
 if f.is_zero() or g.is_zero():return K(0)
 n,m=f.degree(),g.degree()
 if m==0:return g[0]**n
 if n<m:return (-1)**(m*n)*res(g,f,K)
 r=f%g
 if r.is_zero():return K(0)
 return (-1)**(m*n)*g[m]**(n-r.degree())*res(g,r,K)
def box(K,P,rows,grades):
 # Fixed characteristic-zero nominal grades, never use the reduced degree as the putative source grade.
 ip=next((i for i,x in enumerate(rows[:len(grades)]) if x.degree()==grades[i] and x.degree()>0),None);assert ip is not None,('no integral pivot',[x.degree() for x in rows],grades)
 h=rows[ip]
 for q in rows:h=h.gcd(q)
 assert not h.is_zero();qs=[q//h for q in rows];assert all(a*h==q for a,q in zip(qs,rows));z=K(0)
 for r in range(1,80):
  if qs[ip].degree()==0:z=qs[ip][0]
  else:z=res(qs[ip],sum((q*K(r)**i for i,q in enumerate(qs)),P(0)),K)
  if not z.is_zero():break
 assert not z.is_zero();return h,rows[ip].leading_coefficient()*z

def HC(K,X,g,A,B,s):
 Z=-K(4)/3+2*(A+B)-2*A*B;h=(A*B*g**3+(-A-B-A*B)*g*g*X+(1+(A+B)/2)*g*X**2-X**3/3)/Z;p=(X-g*A)*(X-g*B)*(X-g*s);return h,p

def cardinal(K,g,s,y,h,u,A,B):
 P=FP(K);X=P.gen();t=1-g;c=t-g*u;nm=[A*g,B*g,g*s,g*y,c,t];I=lambda a,j=0:sum((a[i]/(j+1+i) for i in range(max(0,a.degree()+1))),K(0));a,b,d,e,f=[I(h,j) for j in range(5)];T=(a*d-b*b)*X**2+(b*d-a*e)*X+b*e-d*d;W=P(1)
 for v in nm:W*=X-v
 Pe,rr=divmod(W,X-c);Pt,rr1=divmod(W,X-t);assert rr.is_zero() and rr1.is_zero()
 return h(c)*I(T*Pe)*T(t)-h(t)*I(T*Pt)*T(c)

def alt_taps(fr,K,g,s,y,u,v):
 P=FP(K);X=P.gen();a,b,lam=2+2*v,2-2*v if fr=='star' else 3+4*v,K(0) if fr=='star' else (1+6*v)/2;ha=(a-1)/2;hb=(b-1-lam)/2;h,p=HC(K,X,g,a,b,s);H0,E3=HC(K,X,K(1),a,b,s);hs=H0(s);t=1-g;c=t-g*u;k=1+2*u-u*u;scale=1/g
 L=X**4-2*scale*X**3+9*scale**2*X**2/7-2*scale**3*X/7+scale**4/70;line=lambda a0,b0:((b-X)*a0+(X-a)*b0)/(b-a)
 la=line(L(a)/ha,L(b)/hb);va=line(K(1),(hb+lam*ha)/hb);vt=line((a**3+a-1-a**4/4)/ha,(b**3+b-1-lam+lam*a**3-b**4/4)/hb)
 m0=s-1-2*hs;m1=s*s/2-s-2*hs;l=(b*m0-m1)/(b-a);r=m0-l
 R=(hs+l*ha+r*hb-va(s)*hs,2*hs+s**3-s**4/4+l*a**3+r*b**3-vt(s)*hs);D=L(s)-la(s)*hs
 def probe(si):
  z=H0(y)+si*E3(y);M=(y-1-2*z,y*y/2-y-2*z,y**3/3-y*y-4*z/3);taps=[(M[2]-(j+k)*M[1]+j*k*M[0])/((i-j)*(i-k)) for i,j,k in ((a,b,s),(b,s,a),(s,a,b))];ra=z+sum(i*j for i,j in zip(taps,(ha,hb,hs)))-va(y)*z;rt=2*z+y**3-y**4/4+sum(i*j**3 for i,j in zip(taps,(a,b,s)))-vt(y)*z
  return [D*e-r*(L(y)-la(y)*z) for e,r in zip((ra,rt),R)]
 sta=probe(K(0));end=probe(K(1));sh=[(2*p(c)-k*p(t))*h-(2*h(c)-k*h(t))*p]+[(b0-a0)*h-a0*p for a0,b0 in zip(sta,end)];return sh

def nodal(K,g,s,y,h,u,A,B):
 # Actual cubic divisibility of the genuine quintic Legendre shape. Unlike the moment check,
 # T is found by restricting the three exact Legendre columns modulo that cubic.
 P=FP(K);X=P.gen();j=K(0)
 if h.degree()!=3:return j
 l=X**4-2*X**3+K(9)*X**2/7-K(2)*X/7+K(1)/70;cc=X**3-3*X*X/2+3*X/5-K(1)/20;basis=[X*l,-l,cc];q=[z%h for z in basis];mat=[[z[i] for z in q] for i in range(3)];W=P(1)
 for k in (A*g,B*g,s*g,y*g,1-g-g*u,1-g):W*=X-k
 r=W%h
 for l0,l1 in itertools.combinations(mat,2):
  V=[l0[i]*l1[j]-l0[j]*l1[i] for i,j in ((1,2),(2,0),(0,1))];S=sum((e*q for e,q in zip(V,basis)),P(0));T,rem=divmod(S,h)
  if not rem.is_zero():return next(x for x in rem.coeffs() if not x.is_zero())
  v=T*l%h
  for i,j in itertools.combinations(range(3),2):
   w=r[i]*v[j]-r[j]*v[i]
   if not w.is_zero():return w
 return K(0)
