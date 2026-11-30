"""True cubic-head pencil; normalize the nonzero L3 coefficient; no nodal weight comparison."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-star-cubic-ordinary-shared-eighth'))
from sym import *
from time import monotonic
import itertools
# Here r=z is the dimensionless affine E coefficient; p=s*y.
def dd(f,*gs):
 ex=[]
 for g in gs:
  j=0
  while f and all(a>=b for a,b in zip(f.degrees(),g.degrees())):
   v,w=divmod(f,g)
   if w:break
   assert rd(v*g)==f;f=v;j+=1
  ex.append(j)
 return f,ex
def lin(f,e):
 q=zero; rem=zero
 for i in range(f.degrees()[4],-1,-1):
  q=rd(q*X+rem);rem=rd(rem*e+co(f,4,i))
 assert rd(q*(X-e)+rem)==f;return q,rem
def vguard(f,gs):
 st,ee=dd(f,*[i for nm,i in gs]);return st,[(nm,e) for (nm,i),e in zip(gs,ee) if e]
@lru_cache(None)
def form():
 U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;e=X*X-4*X+2;H=(6-18*X+9*X*X-X**3)/8;l=2*(X-3)*L%e;lC=2*(X-3)*C%e;D=div(L-l*H,e);V=div(C-lC*H,e);d0,d1,d2=[co(D,4,j) for j in range(3)];d=d0-d2*p;c=t-u;k=1+2*u-u*u;Qh=d2*X*X+d1*X+d2*p;h0,h1,sc=rem2(H,d1,d2);v0,v1,sv=rem2(V,d1,d2);assert sc==d2**2 and sv==d2;h=h0+h1*X;v=v0+v1*X
 P=r*h-d2*v;sc=d*d2**2;S=rd(P*L+sc*C);T=rd(P*l+sc*(lC+r*e))
 ba=div(d2*(S-H*T),e*Qh);assert ba.degrees()[4]==1
 G=rd(2*at(S,c)*at(T,t)-k*at(S,t)*at(T,c))
 n0,n1,sa=rem2(d*T,d1,d2);a0=d2**2*(d2*h0*n0-d1*h1*n0+d2*p*h1*n1);a1=d2**3*(h0*n1-h1*n0);den0=rd(d2*h0*h0-d1*h0*h1+d2*p*h1*h1);den=rd(sa*den0)
 J=rd(den*T*l+e*(a0+a1*X));K=rd(den*T**2*L-S*J);D4raw=div(K,e*Qh);D4,de=dd(D4raw,d2,d);print('ordinary four-head quotient original deflations d2,d',de,'grades',D4.degrees(),flush=True)
 A=at(D4,t);B=at(D4,c);m,r0=lin(D4,t);assert r0==A;qd,mc=lin(m,c);assert rd(qd*(X-t)*(X-c)+(X-t)*mc+A)==D4
 P6=rd(((8*X-56)*d-9*l)*ba+9*d2*T);P6,ex=dd(P6,d2,d);print('true actual sixth quotient d2,d',ex,P6.degrees(),flush=True)
 Hnorm,hx=dd(den0,d2);assert hx==[2] and rd(d2*d2*Hnorm)==den0
 from flint import fmpq_poly as univ
 def ut(q):return univ([q.to_dict().get((0,i,0,0,0),0) for i in range(1+q.degrees()[1])])
 assert ut(d1).gcd(ut(d2))==1
 qs=[('U',U),('d2',d2),('d',d),('H',Hnorm),('E_t',at(e,t)),('E_c',at(e,c)),('Q_t',at(Qh,t)),('Q_c',at(Qh,c))]
 def mark(F):
  st,ex=vguard(F,qs);print('original input',F.degrees(),ex,'=>',st.degrees(),len(st.to_dict()),flush=True);return st
 F=[mark(z) for z in (G,A,B)]
 return F,qs,(S,T,qd,P6,D4)
