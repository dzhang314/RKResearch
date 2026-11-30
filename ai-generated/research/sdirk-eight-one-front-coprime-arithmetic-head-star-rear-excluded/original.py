from geometry import *
from numberfield import unires,deg,QP,pair
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly
from functools import lru_cache
def det(M,can):
 def m(i,j,r,s):return can(M[i][r]*M[j][s]-M[i][s]*M[j][r])
 out=M[0][0]*0
 for i,j in itertools.combinations(range(4),2):
  a,b=[k for k in range(4) if k not in (i,j)];out+=can((-1)**(i+j+1)*m(i,j,0,1)*m(a,b,2,3))
 return can(out)
@lru_cache(None)
def sour(slot):
 D,K,T0,T1,A0,A1,ds=h.directfield(False,slot);E,V,_,q0,q1,_,_=h.cc.setup_front(False,slot);a=h.expr(ds[5]);C=fmpq_mpoly_ctx.get(('y','g','s','v'));Y,g,s,v=C.gens();rel=v*v-fmpq(1,2);can=lambda z:z%rel;one=C.constant(1);zero=one-1
 def cv(z):return C.from_dict({(j,k,i,l):w for (j,i,k,n,l),w in z.to_dict().items() if n==0})
 E,V,K,D,qp,q1,a,hs=[cv(z) for z in (E,V,K,D,h.divide(q0,h.s-a),h.divide(q1,h.s-a),a,h.term(ds[-1],h.s))];q0=g*qp;x=1-g;t=1-2*g;L=[1,-20,90,-140,70];leg=lambda z:can(poly(L,z));q=lambda z:can(q0+q1*z);dl,d2,d3=[der(L,i) for i in (1,2,3)]
 def law(U):
  c=x-g*U;d=x-g*(2-U);k=1+2*U-U**2;return can(((2-U)*leg(c)*q(d)*q(x)-U*leg(d)*q(c)*q(x)+2*(U-1)*k*leg(x)*q(c)*q(d))/(U*(U-1)*(U-2)))
 p3,p4=law(3),law(4);f2=(p4-p3)/5;n=4*f2-p3;d,rem=divmod(f2,g*g);assert not rem;qt=q(t);qx=q(x);us=can(d*qt**2-q1*q1*n);mh=can(qt*(leg(t)*d*d+poly(d2,t)*n*d/2+70*n*n)-q1*n*(poly(dl,t)*d+poly(d3,t)*n/6));k=2*g*g*d-n;rx=can(k*leg(x)*us);rm=can(g*g*qx*mh);rho=[-t*rx+x*rm,rx-rm]
 G=[one]
 for z in [g*a,g*s,g*Y,x]:G=list(map(can,mul(G,[-z,one])))
 G=list(map(can,mul(G,[d*t*t-n,-2*t*d,d])));ml=fmpq_poly(L)/70;ll=ml.coeffs();W=fmpq_poly([sum(ll[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);_,wi,_=W.xgcd(ml)
 def reduce(z):
  z=z[:]
  for j in range(len(z)-1,3,-1):
   p0=z[j]
   for i in range(4):z[j-4+i]-=ll[i]*p0
  return [can(p0) for p0 in (z+[zero]*4)[:4]]
 vv=reduce(mul(mul(rho,mul([q0,q1],[q0,q1])),list(wi.coeffs())));F=det([reduce([zero]*j+G) for j in range(3)]+[vv],can);N=det([[coeff(z,0,i) for i in range(4)] for z in (E,V,K,F)],can);assert N.degrees()[:3]==(0,113,55)
 def div(z,b):
  ct=C.from_dict({m:(-w if m[3]%2 else w) for m,w in b.to_dict().items()});q,r=divmod(can(z*ct),can(b*ct));assert not r and can(q*b)==z;return q
 P0=can(sum((L[i]*(-q0)**i*q1**(4-i) for i in range(5)),zero));A=leg(g*a);S=leg(g*s);U=div(P0,can(A*S))
 for nm,z,n0 in [('g',g,3),('s-a',s-a,2),('H(s)',hs,1),('L(ga)',A,3),('L(gs)',S,3),('pole/anchors',U,2),('q(x)',qx,1),('L(x)',leg(x),1)]:
  for j in range(n0):N=div(N,z)
 assert N.degrees()[:3]==(0,53,19);print('true four cubic original determinant paid factorization',slot,N.degrees(),D.degrees(),flush=True);return D,N,P0,ds
def proj(slot):
 D,N,U,ds=sour(slot);B=pair(D);pr={}
 def R(nm,z):
  a,b,h=unires(B,pair(z),nm);pr[nm]=h;return QP(a),QP(b)
 P,J=R('full',N),R('pole',U)
 def rad(Z):
  p=Z[0]*Z[0]-2*Z[1]*Z[1];f=p.numer();f=f//f.content();h=f//f.gcd(f.derivative());return h//h.content()
 rp,rj=rad(P),rad(J);union=rp*(rj//rp.gcd(rj));print('true outer squarefree union',slot,deg(P),deg(J),rp.degree(),rj.degree(),union.degree(),flush=True)
 for p0 in (20353,28921):
  rr=nmod_poly([int(z) for z in union.coeffs()],p0);assert rr.degree()==1534 and rr.gcd(rr.derivative())==1
 assert (rp.degree(),rj.degree(),union.degree())==(1134,520,1534);return P,J,union,pr
