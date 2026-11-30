"""Exact arithmetic literal front and star rear over K(g), v²=1/2."""
from flint import fmpq_mpoly_ctx,fmpq as Q
from functools import lru_cache
from itertools import product,combinations,permutations
from math import prod
from pathlib import Path
import sympy as sy,json,time
C=fmpq_mpoly_ctx.get(('x','g','s','w','y','v'));x,g,s,w,y,v=C.gens();one=C.constant(1);zero=one-1;rel=v*v-Q(1,2)
def can(a):return a%rel
def co(a,i,j):return C.from_dict({tuple(0 if k==i else d for k,d in enumerate(m)):z for m,z in a.to_dict().items() if m[i]==j})
def bar(a):return C.from_dict({m:(-z if m[-1] else z) for m,z in a.to_dict().items()})
def div(a,b):
 a=can(a);b=can(b)
 if b.degrees()[5]>0:u=bar(b);q,r=divmod(can(a*u),can(b*u))
 else:q,r=divmod(a,b)
 assert not r and can(q*b)==a;return q
def sub(a,i,t):return can(sum((co(a,i,j)*t**j for j in range(a.degrees()[i]+1)),zero))
def hom(a,i,n,d,deg):return can(sum((co(a,i,j)*n**j*d**(deg-j) for j in range(deg+1)),zero))
K=sy.QQ.algebraic_field(sy.sqrt(2));G=sy.Symbol('G')
def tosy(a):
 dd={}
 for ms,z in a.to_dict().items():
  assert not any(ms[i] for i in (0,2,3,4));t=sy.QQ(int(z.p),int(z.q)*(2 if ms[5] else 1));z0=K([t,0]) if ms[5] else K([t]);dd[(ms[1],)]=dd.get((ms[1],),K.zero)+z0
 return sy.Poly.from_dict(dd,G,domain=K)
def back(a):
 dd={}
 for (j,),c in a.rep.to_dict().items():
  cc=c.to_list()
  if cc:dd[(0,j,0,0,0,0)]=Q(int(cc[-1].numerator),int(cc[-1].denominator))
  if len(cc)>1:dd[(0,j,0,0,0,1)]=2*Q(int(cc[-2].numerator),int(cc[-2].denominator))
 return C.from_dict(dd)
def mono_content(ps):
 a=None
 for z in ps:
  dd={}
  for (i,j,k,b,n,t),c in z.to_dict().items():dd.setdefault((i,k,b,n),{})[(0,j,0,0,0,t)]=c
  for d in dd.values():
   g=tosy(C.from_dict(d));a=g.monic() if a is None else a.gcd(g)
   if a.degree()==0:return one
 return back(a)
def nogcd(a,b):z=mono_content((a,b));return div(a,z),div(b,z)
def det(cols):
 return can(sum(((-1)**sum(q[i]>q[j] for i,j in combinations(range(4),2))*prod((cols[k][q[k]] for k in range(4)),start=one) for q in permutations(range(4))),zero))
def qres(P,H,idx):
 n=H.degrees()[idx];a,b,c=co(P,idx,2),co(P,idx,1),co(P,idx,0);assert n>=1 and a
 U,V,D=co(H,idx,n-1),co(H,idx,n),one
 for j in reversed(range(n-1)):
  D=can(a*D);U,V=can(D*co(H,idx,j)-c*V),can(a*U-b*V)
 return div(can(a*U*U-b*U*V+c*V*V),D)
@lru_cache(None)
def source():
 t0=time.monotonic();L=lambda z:can(1+z*(-20+z*(90+z*(-140+70*z))));x0=1-g;sm=2*(x0-g);J=lambda Y:Y**3-9*Y*Y+18*Y-6
 A=2+2*v;B=3+4*v;m=(1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2;Qm=div(can((B-x)*L(g*A)*b+(x-A)*L(g*B)*a),can(a*b*(B-A)));qh=lambda z:can(g*co(Qm,0,0)+co(Qm,0,1)*z)
 H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);D4=div(L(g*s)-can(sub(Qm,0,s)*H4),can((s-A)*(s-B)))
 bt=x*x-sm*x+w;bx=x0*x0-sm*x0+w;U=can(L(x)*qh(sm-x))%bt;qprod=can(qh(x)*qh(sm-x))%bt;dd=div(g*g*qh(x0)*sub(U,0,x0)-(g*g+bx)*L(x0)*qprod,bx);assert dd.degrees()[3]==1
 N,D=nogcd(-co(dd,3,0),co(dd,3,1));Bpol=can(D*(x*x-sm*x)+N);dm=max(U.degrees()[3],qprod.degrees()[3]);rn,rd=nogcd(hom(U,3,N,D,dm),hom(qprod,3,N,D,dm));kn,kd=nogcd(g*g*D+sub(Bpol,0,x0),g*g*D)
 M=can((g*(5*kn+4*kd)-(kn+4*kd)*(1-x))*g*g*rd*L(x)-kd*((1-x)**3-9*g*(1-x)**2+18*g*g*(1-x)-6*g**3)*qh(x)*rn)
 M=div(can(M*can(D**3)),can((x-x0)*Bpol));assert M.degrees()[0]==2;mc=mono_content([M]);mask=[div(co(M,0,j),mc) for j in range(3)];mm=div(mc,can(g*g*can(D**4)));assert mm.degrees()[1]==0
 print('exact arithmetic-head rational functions',D.degrees()[1],rn.degrees()[:2],rd.degrees()[1],mc.degrees()[1],flush=True)
 Lx=L(x);W=sum((a0*Q(1,j-i)*x**i for j,a0 in enumerate((1,-20,90,-140,70)) for i in range(j)),zero);G7=can((x-g*A)*(x-g*B)*(x-x0)*Bpol*(x-g*s)*(x-g*y));Z=can(G7*W)%Lx;rhs=can(rn*qh(x)**2)%Lx;cols=[]
 for i in range(4):cols.append([co(Z,0,j) for j in range(4)]);Z=can(x*Z)%Lx
 rr=[co(rhs,0,i) for i in range(4)];cs=[det(cols[:i]+[rr]+cols[i+1:]) for i in range(4)]
 fc=mono_content(cs);cs=[div(z0,fc) for z0 in cs]
 B0,B1,B2=mask;Z0,Z1,Z2,Z3=cs;R2=can(can(Z2*B0-Z0*B2)**2-can(Z2*B1-Z1*B2)*can(Z1*B0-Z0*B1))
 print('original arithmetic front Cramer content and source grades',fc.degrees()[1],Z3.degrees(),R2.degrees(),flush=True)
 P=C.from_dict({(0,j,k,0,i,t):Q(n,d) for i,j,k,t,n,d in json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Arith']})
 p1=qres(P,Z3,4);p2=qres(P,R2,4);print('original arithmetic head fifth removed',p1.degrees(),p2.degrees(),flush=True)
 A0=qres(D4,p1,2);B0=qres(D4,p2,2);print('true projected gamma degrees',A0.degrees()[1],B0.degrees()[1],flush=True)
 q0,q1=co(qh(x),0,0),co(qh(x),0,1);pole=hom(Lx,0,-q0,q1,4);qmarked=div(pole,can(L(g*A)*L(g*B)));assert qmarked.degrees()[1]==12
 A1=div(A0,can(qmarked**3));B1=div(B0,can(qmarked**3));print('original marked-cubic norm^3 paid',A1.degrees()[1],B1.degrees()[1],flush=True);return A0,B0,A1,B1,qmarked
if __name__=='__main__':source()
