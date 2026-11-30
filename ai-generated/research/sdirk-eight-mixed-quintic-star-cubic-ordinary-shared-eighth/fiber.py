from sym import *
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import field,extend,FP
def Bn(K,z):return FP(K)([K(int(q)) for q in z.coeffs()])
def localshape(K,t,z,p0,u,v):
 P=FP(K);X=P.gen();U=t+1;elt=K(1);L=X**4-2*U*X**3+9*U**2*X**2/7-2*U**3*X/7+U**4/70;C=X**3-3*U*X**2/2+3*U**2*X/5-U**3/20;A=2+2*v;B=2-2*v;e=X*X-4*X+2;h=(6-18*X+9*X*X-X**3)/8;q,rem=divmod(L(z)*C-C(z)*L,X-z);assert rem.is_zero();l0=2*(X-3)*L%e;l1=2*(X-3)*q%e;D=(L-l0*h)//e;W=(q-l1*h)//e;d2=D[2];k=1+2*u-u*u;c=t-u
 din=D[0]-d2*p0;win=W[0]-W[2]*p0;Kdet=D[0]*W[2]-d2*W[0];S=din*q-win*L;T=din*l1-win*l0;QQ=d2*X*X+D[1]*X+d2*p0;P4=e*QQ;P6=P4*(X-c)*(X-t);U0=U
 def I(p,j=0):return sum((a*U0**(i+j)/(i+j+1) for i,a in enumerate(p.coeffs())),K(0))
 rows=[]
 for w in (A,B,c,t):
  Pe,rr=divmod(P6,X-w);assert rr.is_zero();V=Pe*(X-z);rows.append([S(w)*I(V,1),-S(w)*I(V),-(w-z)*T(w)**2])
 def det(r,s,t):return sum((r[i]*(s[j]*t[k]-s[k]*t[j]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),K(0))
 ds=[det(*g) for g in itertools.combinations(rows,3)];non=next((x for x in ds if not x.is_zero()),K(0))
 return non
