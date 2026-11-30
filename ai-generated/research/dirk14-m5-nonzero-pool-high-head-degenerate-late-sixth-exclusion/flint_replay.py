"""Independent FLINT split/extension factorization and gcd replay."""
from flint import nmod_poly as P,nmod_mat as M, fq_default_ctx as FC, fq_default_poly_ctx as PC, fmpz_mod_poly_ctx as MC
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
rsall={1237:[184,435,507,731,803,1054],1361:[228,425,610,752,937,1134],202751:[8122,39185,86172,116580,163567,194630],202987:[9318,19286,22445,180543,183702,193670]}
for p,rs in rsall.items():
 x=P([0,1],p);G=x*P(D,p);Hv=P(H,p); counts={};fail=[]; factor_count=[0,0]
 good=lambda k:counts.__setitem__(k,counts.get(k,0)+1)
 for t,A in permutations(rs,2):
  rat=Hv(t)/Hv(A);a=[];b=[];zs=[]
  for rr in rs:
   if rr in [t,A]:continue
   J,_=divmod(G,x-rr); zs.append(rr)
   a.append(J.integral()(A)/J(rr));b.append(J.integral()(t)/J(rr))
  def det(v):
   return int(M([[int(q) for q in R] for R in (a,[rr*u for rr,u in zip(zs,a)],[(rr-v)*w for rr,w in zip(zs,b)],[rr*(rr-v)*(w-rat*u) for rr,u,w in zip(zs,a,b)])],p).det())
  d0=det(0);d1=det(1);dm=det(-1)
  lin=(d1-dm)*pow(2,-1,p)%p;quad=(d1+dm-2*d0)*pow(2,-1,p)%p
  Jp=P([d0,lin,quad],p)
  assert Jp.degree()==2 and Jp.gcd(Jp.derivative()).degree()==0
  L=[list(map(int,r0)) for r0 in (b,a,[rr*(w-rat*u) for rr,u,w in zip(zs,a,b)])]
  co=[(-1)**i*int(M([r0[:i]+r0[i+1:] for r0 in L],p).det())%p for i in range(4)]
  assert all(co)
  P0,_=divmod(P(D,p),(x-t)*(x-A));Pbar=P0*pow(429,-1,p)
  U=P([],p)
  for rr,r0 in zip(zs,co):
   pr,jj=divmod(Pbar,x-rr)
   assert not jj
   U+=pr*(r0*pow(int(pr(rr)),-1,p)%p)
  for xi in [0,A]:
   l0=int(U(t)/Pbar(t));l1=int(U(xi)/Pbar(xi))
   ll=(l1-l0)*pow((xi-t)%p,-1,p)%p
   linpoly=P([l0-ll*t,ll],p)
   P1, rem=divmod(U-Pbar*linpoly,(x-t)*(x-xi))
   assert not rem
   if Jp.gcd(P1).degree()>0:good(('T3',xi!=0));fail.append((t,A,xi,'T3'));continue
   for Z0,n in Jp.factor()[1]:
    assert n==1
    factor_count[Z0.degree()-1]+=1
    if Z0.degree()==1:
     C=FC(p,1)
     zz=C(int(-Z0[0]/Z0[1]))
    else:
     C=FC(modulus=MC(p)(list(map(int,Z0.coeffs()))))
     zz=C.gen()
    Py=PC(C);y=Py.gen()
    fp=lambda poly:Py(list(map(int,poly.coeffs())))
    P0h=fp(P0)
    P4=fp(Pbar)-fp(Pbar)(zz)/fp(P1)(zz)*fp(P1)
    R3,rem=divmod(P4,y-zz)
    assert not rem
    if R3.gcd(R3.derivative()).degree()>0:good(('repeated R',xi!=0));fail.append((t,A,xi,'rep'))
    if any(not R3(val) for val in [C(0),C(t),C(A),zz]):good(('collision',xi!=0));fail.append((t,A,xi,'coll'))
    fixed=[t]+([xi] if xi else [])
    def rel(aa,bb):return aa**3*(2*bb-aa)*P0h(bb)-bb**3*(2*aa-bb)*P0h(aa)
    for rr in fixed:
     c=C(rr)
     out=c**3*(2*y-c)*P0h-y**3*(2*c-y)*P0h(c)
     if out.gcd(R3).degree()>0:good(('one moving',xi!=0));fail.append((t,A,xi,'one'))
    if (C(t)-2*y).gcd(R3).degree()>0:good(('half',xi!=0));fail.append((t,A,xi,'half'))
    if len(fixed)==2:
     aa,bb=map(C,fixed)
     if not rel(aa,bb) or bb==2*aa or aa==2*bb:good(('fixed',xi!=0));fail.append((t,A,xi,'fix'))
    c0,c1,c2=[R3[i] for i in range(3)]
    YY=(Py([]),Py([1]));XX=(y,Py([]));one=(Py([1]),Py([]));zero=(Py([]),Py([]))
    U0=y*y+c2*y+c1;U1=y+c2
    def plus(a,b):return ((a[0]+b[0])%R3,(a[1]+b[1])%R3)
    def times(a,b):
     e=a[1]*b[1]
     return ((a[0]*b[0]-e*U0)%R3,(a[0]*b[1]+a[1]*b[0]-e*U1)%R3)
    def scale(a,c):return (c*a[0],c*a[1])
    def ev(f,a):
     out=zero
     for v in f.coeffs()[::-1]:out=plus(times(out,a),scale(one,v))
     return out
    def term(a,b):return times(times(times(a,times(a,a)),plus(scale(b,2),scale(a,-1))),ev(P0h,b))
    r,s=plus(term(XX,YY),scale(term(YY,XX),-1))
    norm=(r*(r-s*U1)+s*s*U0)%R3
    if norm.gcd(R3).degree()>0:good(('both moving',xi!=0));fail.append((t,A,xi,'both'))
 assert not fail and not counts,(p,counts,fail)
 assert factor_count[0]+2*factor_count[1]==120
 print(f"{p}: 60 fixed ordered-pair/extra choices, {factor_count[0]} linear and {factor_count[1]} quadratic late labels; all extension gcds nonzero.")
