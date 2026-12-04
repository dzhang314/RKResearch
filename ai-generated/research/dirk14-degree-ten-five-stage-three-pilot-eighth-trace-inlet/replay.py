from flint import arb as A,arb_mat as M,arb_poly as P,ctx
from functools import lru_cache
from math import prod
from itertools import combinations
from sympy import symbols,div,integrate,factor,fraction,resultant,expand,cancel
ctx.prec=900
Z=A(0);O=A(1);X=P([0,1])
def nz(a):assert 0 not in a,a;return a
def close(a,t='1e-24'):assert 0 in a and abs(a).upper()<A(t),a
def dot(p,q):return sum((v*w for v,w in zip(p,q)),Z)
def sole(mat,tar):return [v[0]for v in M(mat).solve(M([[u]for u in tar])).tolist()]
def poly(q):return P(q)
def iso(f,lo,hi,n):
 l,h=A(lo),A(hi);sign=lambda z:1 if z>0 else -1 if z<0 else 0
 s=sign(f(l));assert s*sign(f(h))==-1
 for _ in range(n):
  m=((l+h)/2).mid();q=sign(f(m));assert q
  if q==s:l=m
  else:h=m
 assert s*sign(f(h))==-1
 out=((l+h)/2).mid()+A(0,(h-l).upper());assert l in out and h in out and 0 in f(out)
 return out
# Exact elimination for the two real pilot abscissae.
xx,rr,aa,ss,uu=symbols("x r a s u");b0=xx*(xx-1)
forms=[b0*(2*xx-1),b0*(5*xx**2-5*xx+1),b0*(14*xx**3-21*xx*xx+9*xx-1)]
def ab(f):return factor(aa*f.subs(xx,rr)-integrate(div(f-f.subs(xx,rr),xx-rr,xx)[0],(xx,0,1)))
ff=[ab(f)for f in forms];gg=[ab(integrate(f,(xx,0,xx)))for f in forms]
ee=fraction(factor(ff[0]*gg[1]-ff[1]*gg[0]))[0]
tt=fraction(factor(ss*ff[1]-(uu-rr)*(gg[1]*ff[2]-gg[2]*ff[1])))[0]
res=factor(resultant(ee,tt,aa))
rc=[15120*ss-49,-15120*ss*uu-7560*ss+98*uu,-162000*ss*ss+7560*ss*uu-49*uu*uu]
assert cancel(res/(rr**6*(rr-1)**6*sum(a*rr**(2-k)for k,a in enumerate(rc))))==-518400
u=(5-A(5).sqrt())/10;k=O/10
rc=[15120*k-49,-15120*k*u-7560*k+98*u,-162000*k*k+7560*k*u-49*u*u]
dis=rc[1]**2-4*rc[0]*rc[2];assert dis>0
rs=[(-rc[1]+a*dis.sqrt())/nz(2*rc[0])for a in (1,-1)]
l=5*O/24
c=[Z,u,1-u,u,O,O]+rs+[17*O/100];w=[O/12,l,5*O/12,5*O/12-l,O/12]
A0=[[Z],[u/2,u/2],[u/6,-(7*u-5)/6,O/6],
 [(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],
 [O/6,-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],
 w+[Z]]
b=w+[Z]*4;e0=[O]+[Z]*8;e1=[Z]*5+[O,Z,Z,Z];base=[e0,e1,b]
cp=lambda n:[t**n for t in c]
for k0 in range(6):close(dot(w,cp(k0))-O/(k0+1))
for i in range(5):
 close(sum(A0[i],Z)-c[i]);close(dot(A0[i],cp(1))-c[i]**2/2)
 close(sum((w[j]*A0[j][i]for j in range(i,5)),Z)-w[i]*(1-c[i]))
 close(sum((w[j]*A0[j][i]*c[j]for j in range(i,5)),Z)-w[i]*(1-c[i]**2)/2)
q0=X*(X-1)*(2*X-1);q=X*(X-1)*(5*X**2-5*X+1);q1=X*(X-1)*(14*X**3-21*X**2+9*X-1)
def hil(f,r):
 return sum((f[k]*sum((r**j/(k-j)for j in range(k)),Z)for k in range(1,f.degree()+1)),Z)
def coeff(q):
 v=q(Z);return [v,(q(O)-q(-O))/2,(q(O)+q(-O))/2-v]
def add(i,eta,vv,kidx):
 F=[-t for t in eta]+[Z]*(9-len(eta));F[i]=1/vv
 low=[base[k]for k in kidx];bs=low+[F];D=M([[dot(t,cp(k0))for t in bs]for k0 in range(len(bs))])
 nz(D.det());g=sole(D,[dot(F,cp(k0+1))/(k0+1)for k0 in range(len(bs))])
 row=[vv*(sum((eta[j]*A0[j][v]for j in range(v,i)),Z)+dot(g,[w[v]for w in low])-g[-1]*eta[v])for v in range(i)]
 A0.append(row+[g[-1]]);base.append(F);close(sum(A0[i],Z)-c[i]);return F
for i,r in enumerate(rs):
 fee=lambda a,f:a*f(r)-hil(f,r)
 def equ(a):return fee(a,q0)*fee(a,q.integral())-fee(a,q)*fee(a,q0.integral())
 def tar(a):return k*fee(a,q)-(u-r)*(fee(a,q.integral())*fee(a,q1)-fee(a,q1.integral())*fee(a,q))
 p0,p1,p2=coeff(equ);z0,z1,z2=coeff(tar);nz(p2)
 al=-(p2*z0-z2*p0)/nz(p2*z1-z2*p1)
 close(equ(al));close(tar(al));nz(fee(al,q))
 eta=[w[j]/nz(c[j]-r)for j in range(5)]+[Z]*(i+1)
 vv=1/nz(al+sum(eta,Z));F=add(6+i,eta,vv,(0,1,2))
 # Last scalar test follows from the root of equ; check on physical columns.
 dx=[dot(row,cp(4))-v**5/5 for v,row in zip(c,A0)]
 close(dot(F,dx))
r3=c[8];theta=[a+(u-rs[1])*b for a,b in zip(base[2],base[4])]
# The two nonzero physical inter-pilot taps are checked immediately after construction.
eta=[t/nz(c[i]-r3)for i,t in enumerate(theta[:8])];F3=add(8,eta,-O/10,range(5))
nz(A0[8][6]);nz(A0[8][7])
apply=lambda v:[dot(row,v)for row in A0]
rho=lambda k:[a-t**(k+1)/(k+1)for a,t in zip(apply(cp(k)),c)]
h=rho(2);F6=[h,apply(h),rho(3),[t*u for t,u in zip(c,h)],apply(apply(h)),apply(rho(3)),[t*u for t,u in zip(c,rho(3))],rho(4)]
f1=max(([t*v for t,v in zip(c,f)]for f in F6),key=lambda v:float(abs(dot(b,v)).lower()))
h1=nz(dot(b,f1));f1=[v/h1 for v in f1]
h2=[v*v for v in h];f2=[v-dot(b,h2)*t for v,t in zip(h2,f1)]
for f in base[3:]:close(dot(f,f1))
close(dot(base[5],f2));nz(dot(base[3],f2))
D=M([[dot(v,cp(k))for k in range(6)]for v in base]);nz(D.det())
def decoder(f):return P(sole(D,[dot(v,f)for v in base]))
p1,p2,p6=[decoder(f)for f in (f1,f2,cp(6))]
W=X**6-p6;R=W-W.integral()(O)*p1;Qpol=[p2,R];B=X**2*(X-1)**2;ff=[]
for f in Qpol:
 po,rem=divmod(f.integral(),B)
 for t in rem.coeffs():close(t)
 ff.append(po)
ww=ff[0]*ff[1].derivative()-ff[1]*ff[0].derivative()
y=iso(ww,'1.110','1.113',365);d=p2.integral()(y)/nz(p2(y))
G=P([1,-27,225,-825,1485,-1287,429]);j=lambda s,t:t*G(s*t)
Ra=p1.integral()(y)-d*p1(y)
scale=iso(lambda s:Ra*j(s,O)-j(s,y),'.481','.484',240);j1=nz(j(scale,O))
Jp=X*P([G[k]*scale**k for k in range(7)])*(1/j1)
P0,P1=Qpol;Md=P0(y)*P1-P1(y)*P0;pn=P0.integral()*P1-P1.integral()*P0;qn=P0(y)*P1.integral()-P1(y)*P0.integral()
vs=iso(Md*(p1.integral()-Jp)-p1(y)*pn-p1*qn,'.129','.133',145)
t21=pn(vs)/nz(Md(vs));t22=qn(vs)/nz(Md(vs));ys=[y,vs,3*O/10,16*O/25,22*O/25]
T=[[d],[t21,t22]]
for i,z in enumerate(ys[2:],2):
 fs=[p1,p2,R];tx=sole([[f(t)for t in (y,vs,z)]for f in fs],[p1.integral()(z)-Jp(z),p2.integral()(z),R.integral()(z)])
 T.append(tx[:2]+[Z]*(i-2)+tx[2:])
for z,row in zip(ys,T):
 n=len(row);vd=[z**(k+1)/(k+1)-dot(row,[u**k for u in ys[:n]])for k in range(6)];co=sole(D.transpose(),vd)
 A0.append([dot(co,[v[j]for v in base])for j in range(9)]+row)
c=c+ys;assert A('.481')<scale<A('.484')
for i,row in enumerate(A0):close(sum(row,Z)-c[i])
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def F(rem,lo,old):
  if not rem:yield ();return
  for k in range(lo,rem+1):
   for t in trees(k):
    if k==lo and t<old:continue
    for b in F(rem-k,k,t):yield (t,)+b
 return list(F(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(den(q)for q in t)
@lru_cache(None)
def phi(t):
 if not t:return [O]*len(c)
 return [prod(t,start=O)for t in zip(*([dot(v,phi(b))for v in A0]for b in t))]
defects={};cnt=0
for n in range(1,10):
 defects[n]=[]
 for t in trees(n):
  pv=phi(t);f=[v-x**(n-1)*n/den(t)for x,v in zip(c,pv)];defects[n].append(f)
  if n<=6:close(dot(w,pv)-O/den(t))
  if n<=7:
   for i in [0,5,*range(9,14)]:close(f[i])
  if n==8:
   cnt+=0 not in f[5]
   for i in [0,5,*range(9,14)]:close(f[i]-Jp(c[i])*f[5])
assert cnt>0
def basis(vec,k):
 b={};out=[]
 for v in vec:
  w=list(v)
  for i in sorted(b):
   a=w[i];w=[t-a*z for t,z in zip(w,b[i])]
  cand=[i for i in range(len(w))if i not in b and abs(w[i]).lower()>A('1e-50')]
  if cand:
   i=max(cand,key=lambda j:float(abs(w[j]).lower()));b[i]=[z/nz(w[i])for z in w];out.append(v)
   if len(out)==k:break
 assert len(out)==k;return out
v6=basis(sum((defects[k]for k in range(1,7)),[]),3)
v7=basis(v6+defects[7],5);basis([[t**k for t in c]for k in range(11)]+v6,14)
comp=[[v-f[5]*Jp(t)for v,t in zip(f[:9],c[:9])]for m in range(1,9)for f in defects[m]]
basis(comp,7)
# All eight/ninth shapes are checked separately. For the nona-calculus, a
# separated residual is evidence of failure, never an equality assertion.
J=X*P([v*scale**i for i,v in enumerate([1,-20,120,-300,330,-132])])
mj=[0,5,*range(9,14)];aa=[5,9,10];Z3=M([[J(c[i]),Jp(c[i]),c[i]*Jp(c[i])]for i in aa]);nz(Z3.det())
fails=0
for f in defects[9]:
 co=sole(Z3,[f[i]for i in aa])
 fails+=any(0 not in f[i]-dot(co,[J(c[i]),Jp(c[i]),c[i]*Jp(c[i])])for i in mj)
print("Original five-stage repeated-Lobatto seed passes all 37 scalar weights through order six. The nonzero first measured endpoint is not pure through eight.")
print("Three real pilots, the third coupled to the second; nine-row F6/F7 ranks 3/5 and genuine degree-five decoder. Both hidden poles and third coupling use the actual rows.")
print("Seven distinct measured sites: normalized proper clocks in (1.110,1.113), (.129,.133), 3/10, 16/25, 22/25; non-Jacobi scale in (.481,.484).")
print(f"All 85 original profiles through size seven are pure, all 115 eighth profiles have the required common shape ({cnt} nonzero at the endpoint). P10 plus F6 has full rank 14; compensated F8 has full anchor-zero rank seven on nine rows.")
print(f"Checked all 286 original ninth profiles: {fails} fail the Jacobi shape. No order-fourteen completion or unrestricted width change claimed.")
