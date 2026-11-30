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
def ar(p,v,slot):
 D,K,T0,T1,A0,A1,ds=h.directfield(False,slot);E,V,_,q0,q1,gu,_=h.cc.setup_front(False,slot);a=h.expr(ds[5]);C=nmod_mpoly_ctx.get(('u','y','g','s'),p);u,Y,g,s=C.gens();one=C.constant(1);o=one-1;I=lambda n:pow(n%p,-1,p)
 def cv(z):
  d={}
  for (y,s,g,r,k),w in z.to_dict().items():j=0,y,g,s;d[j]=(d.get(j,0)+int(w.p)*I(int(w.q))*pow(v,k,p))%p
  return C.from_dict(d)
 E,V,K,D,qp,q1,a,hs=[cv(z) for z in (E,V,K,D,h.divide(q0,h.s-a),h.divide(q1,h.s-a),a,h.term(ds[-1],h.s))];q0=g*qp;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;L=[1,-20,90,-140,70];leg=lambda z:poly(L,z);q=lambda z:q0+q1*z
 def div(z,b):a,r=divmod(z,b);assert not r;return a
 T=div(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d),u*u)
 ML=nmod_poly(L,p);ML=ML/ML.leading_coefficient();lm=list(map(int,ML.coeffs()));W=nmod_poly([sum(lm[j]*I(j-i) for j in range(i+1,5)) for i in range(4)],p);_,wi,_=W.xgcd(ML)
 def rem(z):
  z=z.copy()
  for j in range(len(z)-1,3,-1):
   h=z[j]
   for i in range(4):z[j-4+i]-=lm[i]*h
  return (z+[o]*4)[:4]
 A=k*leg(x)*q(c);B=leg(c)*q(x);rho=[-c*A+x*B,A-B];G=[one]
 for z in [g*a,g*s,g*Y,x,c,d]:G=mul(G,[-z,one])
 v0=rem(mul(mul(rho,mul([q0,q1],[q0,q1])),list(map(int,wi.coeffs()))));F=div(div(det4([rem([o]*j+G) for j in range(3)]+[v0]),u),leg(x))
 N=det4([[coeff(z,1,i) for i in range(4)] for z in (E,V,K,F)]);U=sum((a*(-q0)**i*q1**(4-i) for i,a in enumerate(L)),o);ff={'g':g,'sA':s-a,'hs':hs,'ag':leg(g*a),'sg':leg(g*s),'pole':U,'qx':q(x),'Lx':leg(x)};print('arith arith complete three input grades',slot,T.degrees(),F.degrees(),N.degrees(),flush=True)
 for nm,e in (('sA',2),('hs',1),('ag',1),('sg',1)):
  for j in range(e):N=div(N,ff[nm])
 C3=nmod_mpoly_ctx.get(('u','g','s'),p);soft=lambda z:C3.from_dict({(u,g,s):w for (u,y,g,s),w in z.to_dict().items()});tt,nn=soft(T),soft(N);R=tt.resultant(nn,0);print('arithmetic head/arith exact-grade pilot inner',slot,R.degrees(),len(R),flush=True)
 for nm,e in (('g',19),('pole',3),('qx',2)):
  z=soft(ff[nm])
  for j in range(e):R=div(R,z)
 C2=nmod_mpoly_ctx.get(('g','s'),p);hard=lambda z:C2.from_dict({(g,s):w for (u,g,s),w in z.to_dict().items()});dd,rr=hard(soft(D)),hard(R);P=dd.resultant(rr,1);da=P.to_dict();raw=nmod_poly([int(da.get((i,0),0)) for i in range(P.degrees()[0]+1)],p);sf=raw//raw.gcd(raw.derivative());print('arith-arith both prospective exact-degree residual',slot,rr.degrees(),raw.degree(),sf.degree(),flush=True);return locals()
