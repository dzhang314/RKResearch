"""Literal h5=0 predecessor taps and the reduced fourth-amplitude and Legendre gap profile, independent third place."""
from terminal import *
from flint import nmod
from projectors import ures
def direct(fr,p,v):
 arows,_,aux=rows(fr);A0,B0,hA0,hB0,H0,C0,L0,q0,ell0=aux;N=lambda x:nmod(x,p);P=lambda a:M(a,p);X=P([0,1]);one=N(1);V=N(v);A=2+V;B=(2-V if fr=='star' else 3+2*V);m=0*V if fr=='star' else (1+3*V)/2;ha=(A-1)/2;hb=(B-1-m)/2
 def table(z):
  ds={}
  for (x,y,s,t,k),w in z.to_dict().items():
   mm=x,y,s,t;ds[mm]=(ds.get(mm,0)+int(w.p)*pow(int(w.q),-1,p)*pow(v,k,p))%p
  return ds
 def val(c,x,y,s,t):return N(sum(a*pow(int(x),i,p)*pow(int(y),j,p)*pow(int(s),k,p)*pow(int(t),n,p) for (i,j,k,n),a in c.items())%p)
 cols=list(map(table,arows));H4=(A*B+(-A-B-A*B)*X+(1+(A+B)/2)*X*X-X**3/3)/(-4*one/3+2*(A+B)-2*A*B)
 def line(x,y):return ((B-X)*x+(X-A)*y)/(B-A)
 E=lambda x:(x-A)*(x-B);E1=line(one,(hb+m*ha)/hb);E2=line((A**3+A-1-A**4/4)/ha,(B**3+B-1-m+m*A**3-B**4/4)/hb)
 count=0;phi=X**3-4*X*X-X+2
 for s0 in range(1,13):
  s=N(s0)
  for yy in range(17,36):
   Y=N(yy);h4=H4(s);ds=[A,B,s]
   if len(set(int(x) for x in (A,B,s,Y)))<4:continue
   for t0 in range(41,44):
    t=N(t0);U=t+1;C=X**3-3*U*X*X/2+3*U*U*X/5-U**3/20;L=X**4-2*U*X**3+9*U*U*X*X/7-2*U**3*X/7+U**4/70
    L2=line(L(A)/ha,L(B)/hb);m0=s-1-2*h4;m1=s*s/2-s-2*h4;a=(B*m0-m1)/(B-A);b=m0-a;Ra=h4+a*ha+b*hb-E1(s)*h4;Rt=2*h4+s**3-s**4/4+a*A**3+b*B**3-E2(s)*h4;D=L(s)-L2(s)*h4
    def taps(h):
     moments=(Y-1-2*h,Y*Y/2-Y-2*h,Y**3/3-Y*Y-4*h/3)
     ws=[(moments[2]-(j+k)*moments[1]+j*k*moments[0])/((i-j)*(i-k)) for i,j,k in ((A,B,s),(B,s,A),(s,A,B))]
     return [(D*(h+sum(w*h0 for w,h0 in zip(ws,(ha,hb,h4)))-E1(Y)*h)-Ra*(L(Y)-L2(Y)*h))/E(s),(D*(2*h+Y**3-Y**4/4+sum(w*i**3 for w,i in zip(ws,ds))-E2(Y)*h)-Rt*(L(Y)-L2(Y)*h))/E(s)]
    w0,w1=taps(0*one);u0,u1=taps(one);a0,a1=u0-w0,u1-w1;V0,V1,Q,FF,M0=[val(d,0,Y,s,t) for d in cols]
    assert (V0,V1)==(w0,w1) and (V0*a1-V1*a0)*E(s)==E(Y)*(Y-s)*D*Q
    q,r=divmod(L(Y)*C-C(Y)*L,X-Y);assert r.is_zero();l=line(q(A)/ha,q(B)/hb)
    assert FF*E(s)==h4*l(s)-q(s);hs=2*q(t-X)*l(t)-(1+2*X-X*X)*q(t)*l(t-X)
    assert M0==phi.resultant(hs);count+=1
 print('direct actual four/five taps, no continuation at Y, cofitted reduced quadratic gap polynomial and cubic norm',fr,p,v,count,flush=True)
 cs=originals(fr);P0,U0,R0,H0=[table(z) for z in cs];bb,hh=mod(p,v,fr);m=len(bb.coeffs())-1
 def pol(c,t):return P([sum(a*pow(t,j,p) for (i,y,s,j),a in c.items() if y==k)%p for k in range(1+max(k[1] for k in c))])
 sc=None
 for ti in range(462):
  a,b=pol(P0,ti),pol(R0,ti);z=ures(a,b,10,15)
  if sc is None and bb(ti)!=0:sc=z/bb(ti);assert sc
  if sc is not None:assert z==sc*bb(ti)
 assert sc and m==460;print('independent whole terminal projector verified by 462 original scalar Sylvesters',fr,p,v,flush=True)
if __name__=='__main__':
 for n in ('star','arithmetic'):
  for v in (3100,-3100):direct(n,12289,v)
