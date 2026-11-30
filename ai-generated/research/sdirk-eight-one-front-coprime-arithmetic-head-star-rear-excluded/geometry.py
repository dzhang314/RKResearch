from pathlib import Path
import sys,itertools
from time import monotonic
RR=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(RR/'sdirk-eight-one-front-coprime-full-clock-finite'))
import heads as h
from flint import nmod_mpoly_ctx,nmod_poly
def conv(p,v,src):
 CX=nmod_mpoly_ctx.get(('y','g','s'),p);t={}
 for (y,s,g,r,w),c in src.to_dict().items():assert not r;k=(y,g,s);t[k]=(t.get(k,0)+int(c.p)*pow(int(c.q),-1,p)*pow(v,w,p))%p
 return CX.from_dict(t)
def coeff(f,z,j):
 C=f.context();return C.from_dict({tuple(0 if i==z else t for i,t in enumerate(k)):v for k,v in f.to_dict().items() if k[z]==j})
def poly(a,z):
 o=z*0
 for x in list(a)[::-1]:o=o*z+x
 return o
def mul(a,b):
 o=a[0]*0;r=[o]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]+=x*y
 return r
def der(x,n):
 for i in range(n):x=[m*c for m,c in enumerate(x)][1:]
 return x
def det4(M):
 def m(a,b,x,y):return M[a][x]*M[b][y]-M[a][y]*M[b][x]
 o=M[0][0]*0
 for i,j in itertools.combinations(range(4),2):
  a,b=[k for k in range(4) if k not in (i,j)];o+=(-1)**(i+j+1)*m(i,j,0,1)*m(a,b,2,3)
 return o
def calc(p,v,slot):
 D,K,T0,T1,A0,A1,ds=h.directfield(False,slot);E,V,_,q0,q1,guards,_=h.cc.setup_front(False,slot);a=h.expr(ds[5]);cvt=lambda z:conv(p,v,z);E,V,K,D,qp,q1,a,hs=[cvt(x) for x in (E,V,K,D,h.divide(q0,h.s-a),h.divide(q1,h.s-a),a,h.term(ds[-1],h.s))]
 C=K.context();Y,g,s=C.gens();one=C.constant(1);o=one-1;I=lambda n:pow(n%p,-1,p);x=1-g;t=1-2*g;q0=g*qp;q=lambda z:q0+q1*z;L=[1,-20,90,-140,70];leg=lambda z:poly(L,z);D1,D2,D3=[der(L,i) for i in (1,2,3)]
 def f(u):
  c=x-g*u;d=x-g*(2-u);k=1+2*u-u*u;return ((2-u)*leg(c)*q(d)*q(x)-u*leg(d)*q(c)*q(x)+2*(u-1)*k*leg(x)*q(c)*q(d))*I(u*(u-1)*(u-2))
 f3,f4=f(3),f(4);f2=(f4-f3)*I(5);n=4*f2-f3;d,r=divmod(f2,g*g);assert not r;qt=q(t);qx=q(x);us=d*qt*qt-q1*q1*n
 mh=qt*(leg(t)*d*d+poly(D2,t)*n*d*I(2)+70*n*n)-q1*n*(poly(D1,t)*d+poly(D3,t)*n*I(6))
 k=2*g*g*d-n;rx=k*leg(x)*us;rm=g*g*qx*mh;rho=[-t*rx+x*rm,rx-rm]
 G=[one]
 for z in [g*a,g*s,g*Y,x]:G=mul(G,[-z,one])
 G=mul(G,[d*t*t-n,-2*t*d,d]);ml=nmod_poly(L,p);ml=ml/ml.leading_coefficient();ls=list(map(int,ml.coeffs()));W=nmod_poly([sum(ls[j]*I(j-i) for j in range(i+1,5)) for i in range(4)],p);_,wi,_=W.xgcd(ml)
 def rem(z):
  z=z[:]
  for j in range(len(z)-1,3,-1):
   a=z[j]
   for i in range(4):z[j-4+i]-=a*ls[i]
  return (z+[o]*4)[:4]
 V0=rem(mul(mul(rho,mul([q0,q1],[q0,q1])),list(map(int,wi.coeffs()))));F=det4([rem([o]*j+G) for j in range(3)]+[V0]);assert F.degrees()[0]==3;op=[E,V,K,F];rows=[[coeff(z,0,j) for j in range(4)] for z in op];N=det4(rows)
 print('actual arithmetic head four cubic determinant',p,v,slot,'rows',[z.degrees() for z in op],'D',D.degrees(),'nodal',N.degrees(),'gcd with diagonal',D.gcd(N).degrees(),flush=True)
 lg=lambda z:sum((a*(-q0)**i*q1**(4-i) for i,a in enumerate(L)),o)
 guards={'g':g,'sA':s-a,'hs':hs,'aGauss':leg(g*a),'sGauss':leg(g*s),'pole':lg(q0),'qx':qx,'starD':d,'omzero':n,'radq':us,'Lx':leg(x)}
 for nm,z in guards.items():
  parts=[]
  while (h0:=N.gcd(z)).total_degree()>0:
   N=N//h0;parts.append(h0.degrees())
  if parts:pass
 C2=nmod_mpoly_ctx.get(('g','s'),p);U=lambda z:C2.from_dict({(g,s):w for (y,g,s),w in z.to_dict().items()});dd,nn=U(D),U(N);P=dd.resultant(nn,1);dt=P.to_dict();R=nmod_poly([int(dt.get((i,0),0)) for i in range(P.degrees()[0]+1)],p);sf=R//R.gcd(R.derivative());print('actual arithmetic head/star residual cleaned full diagonal',slot,nn.degrees(),R.degree(),sf.degree(),flush=True);return locals()
