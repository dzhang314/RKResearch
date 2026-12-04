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

# The geometry is itself specified by seven rational equations and a strict
# interval contraction. Verify its pin before loading the shared proof.
import os,sys,hashlib,importlib.util
from pathlib import Path
geom_name="dirk14-degree-nine-five-proper-affine-moment-geometry"
root=Path(__file__).resolve().parent.parent
gpath=root/geom_name
if not gpath.exists():gpath=Path(os.environ["RK_RESEARCH_DIR"])/geom_name
manifest=(gpath/"SHA256SUMS").read_bytes()
assert hashlib.sha256(manifest).hexdigest()=="cf8b70a4d6d0fb3988988f849dc28515bb975927e406b38dbc23207d28041597"
for ln in manifest.decode().splitlines():
    h,key=ln.split();assert hashlib.sha256((gpath/key).read_bytes()).hexdigest()==h
spec=importlib.util.spec_from_file_location("geometry",gpath/"replay.py");geom=importlib.util.module_from_spec(spec);spec.loader.exec_module(geom)
clocks=geom.run();ctx.prec=900
scale=clocks[0];ys=[t/scale for t in clocks[1:]];u=(5-A(5).sqrt())/10
H=P([1,-20,120,-300,330,-132]);G=P([1,-27,225,-825,1485,-1287,429])
Jp=X*P([G[k]*scale**k for k in range(7)])*(1/G(scale))
hp=X*P([H[k]*scale**k for k in range(6)])
V=[hp,Jp,X*Jp]
B=X*(X-1);cols=[B*X**i for i in range(5)]
mm=[p.integral()(O) for p in cols]
E=[[p.integral()(t)-Jp(t)*x for x,p in zip(mm,cols)]for t in ys[:2]]
Zy=[[p(t)for p in cols]for t in ys[:2]]
def null(rows,i):
 n=len(rows);return sole(M([v[:n]for v in rows]),[-v[i]for v in rows])+[O if ix==i else Z for ix in range(n,5)]
pker=null(Zy+E,4)
def first_pair(k):
 qa=15120*k-49;qb=-15120*k*u-7560*k+98*u;qc=-162000*k*k+7560*k*u-49*u*u
 dis=qb**2-4*qa*qc;assert dis>0
 rr=[(-qb+e*dis.sqrt())/nz(2*qa)for e in(1,-1)]
 rows=[]
 for r in rr:
  f= -(-4500*k*r+2250*k+420*r**3-420*r**2*u-420*r**2+420*r*u+91*r-91*u)/nz(30*(-900*k*r**2+900*k*r-180*k+84*r**4-84*r**3*u-126*r**3+126*r**2*u+56*r**2-56*r*u-7*r+7*u))
  fs=[f]
  for m in range(4):fs.append(r*fs[-1]-mm[m])
  rows.append([(u-r)*t for t in fs])
 return rr,rows,[t-z for t,z in zip(*rows)]
from sympy import Poly,Rational
e2,e1,e0=Poly(ee,aa).all_coeffs();t2,t1,t0=Poly(tt,aa).all_coeffs()
algen=(t2*e0-e2*t0)/(e2*t1-t2*e1)
closedB=-(-4500*ss*rr+2250*ss+420*rr**3-420*rr**2*uu-420*rr**2+420*rr*uu+91*rr-91*uu)/(30*(-900*ss*rr**2+900*ss*rr-180*ss+84*rr**4-84*rr**3*uu-126*rr**3+126*rr**2*uu+56*rr**2-56*rr*uu-7*rr+7*uu))
assert cancel(algen*rr*(rr-1)-rr+Rational(1,2)-closedB)==0
k=iso(lambda k:dot(first_pair(k)[2],pker),".00603",".00606",165)
rr,Fs,U=first_pair(k);mN=[null([Zy[0],E[0],U],i)for i in(3,4)]
Hms=[P([])]+[P(mm[:m][::-1])for m in range(1,5)]
nt=[P(v)for v in mN]
pt=[(u-X)*sum((t*a for t,a in zip(Hms,v)),P([]))+dot(Fs[0],v)for v in mN]
Q=pt[0]*nt[1]-pt[1]*nt[0]
rthird=iso(Q,'.453','.456',123)
nu=pt[0](rthird)/nz(nt[0](rthird))
mu=(nu+(u-rthird)*(rthird-O/2))/nz(B(rthird))
Wf=[nu*rthird**m-(u-rthird)*h(rthird)-f for m,(h,f)in enumerate(zip(Hms,Fs[0]))]
lowrows=[Zy[0],U,Wf];six=sole(M([[v[i]for v in lowrows]for i in range(3)]),E[0][:3])
lowrows2=[Zy[0],Zy[1],U,Wf];six2=sole(M([[v[i]for v in lowrows2]for i in range(4)]),E[1][:4])
for i in range(5):
 close(dot(six,[v[i]for v in lowrows])-E[0][i])
 close(dot(six2,[v[i]for v in lowrows2])-E[1][i])
# Rank/division witnesses for exact propagation of the two null conditions:
# first row's residual is not a pure evaluation and Wf really appears there.
nz(six[2]);nz(M([v[:4]for v in Zy+E]).det());nz(M([v[:3]for v in [Zy[0],E[0],U]]).det())
T=[[six[0]],[six2[0],six2[1]]]
rc=[15120*k-49,-15120*k*u-7560*k+98*u,-162000*k*k+7560*k*u-49*u*u]
dis=rc[1]**2-4*rc[0]*rc[2];assert dis>0
rs=[(-rc[1]+a*dis.sqrt())/nz(2*rc[0])for a in (1,-1)]
l=5*O/24
c=[Z,u,1-u,u,O,O]+rs+[rthird];w=[O/12,l,5*O/12,5*O/12-l,O/12]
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

for r,F,ff in zip(rs,base[3:5],Fs):
 for p,n in zip(cols,ff):close((u-r)*dot(F,[p(t)for t in c])-n)
r3=c[8];theta=[a+(u-rs[1])*b for a,b in zip(base[2],base[4])]
eta=[t/nz(c[i]-r3)for i,t in enumerate(theta[:8])]
alpha3=(mu-(u-rs[1])*sum(base[4],Z))/nz(rs[1]-r3)
vv3=1/nz(alpha3+sum(eta,Z));F3=add(8,eta,vv3,range(5))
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

W=X**6-p6;R=W-W.integral()(O)*p1
for p in [p1,p2,R]:
 coeff=[divmod(p,B)[0][i]for i in range(5)]
 for q in divmod(p,B)[1].coeffs():close(q)
 close(dot(U,coeff));close(dot(Wf,coeff))
# Complete T, now for all six anchored degree-seven columns, from the previously
# proved nested property. First three numerical entries were earned above.
mat=M([[p(t)for p in V]for t in [O]+ys[:2]]);nz(mat.det())
qs=[B*X**i for i in range(6)];target=[]
for p in qs:
 ip=p.integral();t=[ip(O)]
 for i in range(2):t.append(ip(ys[i])-dot(T[i],[p(y)for y in ys[:i+1]]))
 target.append(sole(mat,t))
for i in (3,4,5):
 t=ys[i-1];mat=M([[p(y)for y in ys[:i]]for p in qs[:i]]);nz(mat.det())
 vals=[p.integral()(t)-dot(v,[q(t)for q in V])for p,v in zip(qs,target)]
 row=sole(mat,vals[:i]);T.append(row)
 for col,v in zip(qs,vals):close(dot(row,[col(y)for y in ys[:i]])-v)
close(T[-1][-1])
for t,row in zip(ys,T):
 for p in (p1,p2,R):
  close(p.integral()(t)-dot(row,[p(y)for y in ys[:len(row)]])-Jp(t)*p.integral()(O))
for z,row in zip(ys,T):
 n=len(row);vd=[z**(k+1)/(k+1)-dot(row,[u**k for u in ys[:n]])for k in range(6)];co=sole(D.transpose(),vd)
 A0.append([dot(co,[v[j]for v in base])for j in range(9)]+row)
c=c+ys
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

mj=[0,5,*range(9,14)];aa=[5,9,10];Z3=M([[p(c[i])for p in V]for i in aa]);nz(Z3.det())
ninth_nonzero=0
for f in defects[9]:
 co=sole(Z3,[f[i]for i in aa])
 for i in mj:close(f[i]-dot(co,[q(c[i])for q in V]))
 ninth_nonzero+=any(0 not in a for a in co)
assert len(defects[9])==286 and sum(len(defects[n])for n in range(1,8))==85 and len(defects[8])==115
print("Genuine nine-row repeated-Lobatto seed plus three pilots, with F6/F7 ranks 3/5 and invertible P5 decoder. Third pilot uses the earlier rows.")
print("Five actual appended DIRK rows. Seven distinct measured sites; non-Jacobi scale in (.923,.924), hidden-pair k in (.00603,.00606), coupled third pilot in (.453,.456).")
print(f"All 85 profiles through size seven pure. All 115 original eighth profiles fit their required one-dimensional shape ({cnt} genuinely nonzero).")
print(f"All 286 original size-nine profiles fit their required three-dimensional shape on all seven measured sites ({ninth_nonzero} genuinely nonzero).")
# The sole extra polynomial direction at size ten comes from I(Y^2 P)
# in the affine moment lemma. Check every genuine tree at the six nonzero
# nodes against the degree-nine Jacobi space; the origin is pure automatically.
W10=[X*P([t*scale**i for i,t in enumerate([1,-14,56,-84,42])])]+V+[X*X*Jp]
nodes=mj[1:];V10R=M([[p(c[i])for p in W10]for i in nodes]);mat=M(V10R.tolist()[:5]);nz(mat.det());wt=sole(mat.transpose(),V10R.tolist()[-1])
for t in trees(10):
 f=[phi(t)[i]-c[i]**9*10/den(t)for i in nodes]
 close(f[-1]-dot(wt,f[:-1]));close(phi(t)[0])
assert len(trees(10))==719
print("All 719 original size-ten profiles fit the required five-dimensional shape on the same seven sites.")
print("Fourteen-row P10+F6 decoder full; on nine rows the compensated-through-eight columns have full seven-dimensional anchor-zero span.")
print("No output weights, six terminal rows, order-fourteen method, or improved stage bound are claimed.")
