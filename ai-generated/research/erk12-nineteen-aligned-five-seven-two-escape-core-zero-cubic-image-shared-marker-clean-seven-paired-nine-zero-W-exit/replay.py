import sympy as sp

S,x,r,v=sp.symbols("S x r v")
q=sp.Rational
X=[1,2,2,S,S]
V=[1,-4,0,S*S*(2-S),0]
W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),
                           (1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(X,V)))
assert sp.factor(M.det())==-8*S**3*(S-2)**3*(S-1)/5
Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
w=lambda a,b:sp.factor((wc*rhs(a,b))[0])
FA=[];FB=[];DD=[]
for f,ff,model in [([a**5 for a in X],r**5,x**6/6),
                   ([a*a*b for a,b in zip(X,V)],r*r*v,sp.S.Zero),
                   (W,w(r,v),sp.S.Zero)]:
 c=sp.Matrix([f])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2]
 LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=((S-x)*L2+(x-2)*LS)/(S-2)
 E=sp.factor(ff-(c*base(r,v))[0]-((r-1)*v-(wc*base(r,v))[0])*L)
 C0=sp.factor(adv(x,0)-model-w(x,0)*L)
 assert all(sp.cancel(E.subs(r,z))==0 for z in (2,S))
 FA.append(sp.factor(E.subs(v,0)))
 FB.append(sp.factor(sp.diff(E,v)))
 DD.append(sp.factor(C0/(x*x*(x-S)*(x-2))))




z=sp.symbols('z')
red=lambda a:sp.factor(sp.cancel(a))
D=sp.Matrix([red(a*x*x*(x-2)*(x-S))for a in DD])
a8=sp.Matrix(FA); b8=sp.Matrix(FB)
at=lambda a:a.subs(x,r)
tau=red(-at(D[0])/at(a8[0]))
zeta=red((-at(D[1])-tau*at(a8[1]))/at(b8[1]))
V8=red(zeta/tau); U=red((r-1)*v-(wc*base(r,v))[0])
W8=red(w(r,V8)); W9=red(w(r,0)+U*tau)
assert all(red(g)==0 for g in at(D)+tau*at(a8)+zeta*at(b8))

T=lambda z:3*z*z-15*z+20
B=-3*S*S+2*S*r+11*S-5*r-10
Gamma=(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S
Z=r*(r-2)*(2*r-5)-S*T(r)
Vnum=-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r
assert sp.cancel(at(D[0])-r*r*(r-2)*(r-S)*Gamma/(12*T(S)))==0
assert sp.cancel(at(a8[0])+S*r*(r-1)*(r-2)*(r-S)*B/T(S))==0
assert sp.cancel(at(b8[0]))==0
assert sp.cancel(at(b8[1])-(r-S)*(r-2))==0
assert sp.cancel(tau-r*Gamma/(12*S*(r-1)*B))==0
assert sp.cancel(V8+r*r*Vnum/Gamma)==0
assert sp.cancel(W9+r**3*T(S)*Z/(12*S*B))==0
assert sp.cancel(U+5*r*(r-1)*(r-2)*(r-S))==0
print('paired original ninth-row reconstruction, including true zero W condition: exact')
U=T(r); R=(r-2)*(2*r-5); S2=r*R-2*U
q0,q1,q2,q3,q4,xi,tt=sp.symbols('q0 q1 q2 q3 q4 xi tt')
coeff=[q0,q1,q2,q3,q4]
P=lambda z:sum(q*z**i for i,q in enumerate(coeff))
pe=sum(q*xi**i*R**i*U**(4-i)for i,q in enumerate(coeff))
p2=sum(q*(2*xi)**i*r**(4-i)for i,q in enumerate(coeff))
N=8*r*r*pe-R*R*(3*r*r*R*R-15*r*R*U+20*U*U)*p2
assert sp.cancel(N-r*r*U**4*(8*P(xi*R/U)-(r*R/U)**2*T(r*R/U)*P(2*xi/r)))==0
Q,rem=sp.div(N,S2,r)
assert rem==0 and sp.degree(Q,r)==11 and sp.expand(Q).coeff(r,11)==-24*q0
assert sp.gcd(S2,r*U)==1
print('degree-fourteen projection and exact old cubic factor: degree eleven')


from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
from itertools import permutations,combinations
from math import prod

def modular(p):
 F=fmpz_mod_poly_ctx(p);r=F.gen()
 D=F([-1,20,-120,300,-330,132]); labs=sorted(int(z)for z,m in D.roots() if m==1)
 assert len(labs)==5
 U=3*r*r-15*r+20; R=(r-2)*(2*r-5); b2=r*R-2*U
 count=Counter()
 for e,xi in permutations(labs,2):
  P=D//(r-e)
  pe=sum((int(a)*xi**i*R**i*U**(4-i) for i,a in enumerate(P.coeffs())),F([]))
  p2=sum((int(a)*(2*xi)**i*r**(4-i) for i,a in enumerate(P.coeffs())),F([]))
  N=8*r*r*pe-R*R*(3*r*r*R*R-15*r*R*U+20*U*U)*p2
  Q,rem=divmod(N,b2)
  assert rem==0
  count['degree',N.degree(),Q.degree(),Q.gcd(Q.derivative()).degree()]+=1
  for fac,m in Q.factor()[1]:
   W=fq_default_ctx(modulus=fac,var='j');Z=fq_default_poly_ctx(W);a=W.gen()
   im=lambda f: sum((W(int(c))*a**i for i,c in enumerate(f.coeffs())),W(0))
   if im(U)==0: count['bad U']+=fac.degree();continue
   s=a*im(R)/im(U)
   b=-3*s*s+2*s*a+11*s-5*a-10
   g=(-9*s**3+21*s*s+8*s-20)*a+(6*s*s-18*s+8)*a*a+18*s**3-66*s*s+60*s
   vnum=-9*s**3*a*a+36*s**3*a-36*s**3+6*s*s*a**3+15*s*s*a*a-130*s*s*a+148*s*s-24*s*a**3+50*s*a*a+84*s*a-160*s+24*a**3-92*a*a+80*a
   T=3*s*s-15*s+20
   if a in (0,1,2,s) or s in (0,1,2) or b==0 or g==0 or vnum==0 or T==0 or a==0:
    count['bad labels',fac.degree(),a in (0,1,2,s),s in (0,1,2),b==0,g==0,vnum==0,T==0]+=fac.degree(); continue
   t=W(xi)/a; pp=lambda x:sum((W(int(c))*x**i for i,c in enumerate(P.coeffs())),W(0))
   if pp(2*t)==0:count['bad P2',e,xi,fac.degree()]+=fac.degree();continue
   count['fresh']+=fac.degree()
 
   C=Z.gen(); iv=lambda b:pow(int(b)%p,-1,p)
   dot=lambda v,w:sum((x*y for x,y in zip(v,w)),W(0))
   X=[W(1),W(2),W(2),s,s]; V=[W(1),W(-4),W(0),s*s*(2-s),W(0)]
   Aw=[W(0),W(0),W(-4)*iv(3),s*s*(s-1)*(3*s-7)*iv(3),-s**3*T*iv(12)]
   B=lambda z,v:[z,z*z,z**3,v,z**4+(z-1)*v*iv(5)]
   g0=lambda z,v:[(z*z-v)*iv(2),(z**3-v)*iv(3),(z**4+(z-2)*v)*iv(4),(1-z)*v,(z**5+v*(z*z+z-3))*iv(5)]
   Ms=[list(r0)for r0 in zip(*(B(z,v)for z,v in zip(X,V)))]
   Mi=[v+[W(int(i==j))for j in range(5)]for i,v in enumerate(Ms)]
   for i in range(5):
    k=next(j for j in range(i,5)if Mi[j][i]!=0)
    Mi[i],Mi[k]=Mi[k],Mi[i]; de=Mi[i][i];Mi[i]=[x/de for x in Mi[i]]
    for j in range(5):
     if i!=j: Mi[j]=[x-Mi[j][i]*y for x,y in zip(Mi[j],Mi[i])]
   Mi=[u[5:]for u in Mi]
   coeff=lambda f:[dot(f,v)for v in zip(*Mi)]
   trueU=[(z-1)*v for z,v in zip(X,V)]
   wr=coeff(trueU); w0=lambda z,v:dot(wr,g0(z,v))
   cr=[coeff([z**5 for z in X]),coeff([z*z*v for z,v in zip(X,V)]),coeff(Aw)]
   sc=lambda i,z:z**6*iv(6)if i==0 else W(0)
   L=[]
   for i,f in enumerate(cr):
    L2=(dot(f,g0(W(2),W(0)))-sc(i,W(2)))/Aw[2]
    LS=(dot(f,g0(s,W(0)))-sc(i,s))/Aw[4]
    L.append(((s-C)*L2+(C-2)*LS)/(s-2))
   add=lambda z,v,w:[u-dot(f,B(z,v))-ell*((z-1)*v-dot(wr,B(z,v)))for u,f,ell in zip((z**5,z*z*v,w),cr,L)]
   base0=lambda z,v:[dot(f,g0(z,v))-sc(i,z)-h*w0(z,v) for i,(f,h)in enumerate(zip(cr,L))]
   vv=-a*a*vnum/g
   w8=w0(a,vv)
   tap=a*g/(12*s*(a-1)*b)
   dU=lambda z,v:(z-1)*v-dot(wr,B(z,v))
   assert tap!=0 and vv!=0
   assert w0(a,W(0))+tap*dU(a,vv)==0
   d9=base0(a,W(0));e8=add(a,vv,w8)
   assert all((h+tap*k)(a)==0 for h,k in zip(d9,e8))
   # Independently build the strict paid rows and their true W advances.
   xall=X+[a,a]; vall=V+[vv,W(0)]; wall=Aw+[w8,W(0)]
   acts=w0(a,vv)
   Xi=(12*s*(a-1)*b)
   assert tap*Xi==a*g
   original_inputs=list(zip(*(B(x,v)for x,v in zip(xall,vall))))
   drives=[(x-1)*v for x,v in zip(xall,vall)]
   original_higher=[[x**5 for x in xall],[x*x*v for x,v in zip(xall,vall)],wall]
   tap0=lambda z,v:[dot(row,g0(z,v))for row in Mi]
   Nold=[tap0(xall[i],vall[i])+[W(0),W(0)]for i in range(6)]
   paid8=[dot(row,B(a,vv))for row in Mi]
   Nold.append([x-tap*y for x,y in zip(tap0(a,W(0)),paid8)]+[tap,W(0)])
   assert all(Nold[i][j]==0 for i in range(7)for j in range(i,7))
   assert all(dot(row,drives)==w for row,w in zip(Nold,wall))
   assert all(dot(Nold[-1],f)==sc(i,a) for i,f in enumerate(original_higher))
 
   zr=[W(1),W(2),s,a]; vr=[W(1),W(-4),V[3],vv]; ws=[W(0),W(0),Aw[3],w8]
   lag=lambda vals:sum((v*prod((C-x)/(z-x)for x in zr if z!=x) for z,v in zip(zr,vals)),Z([]))
   Vu=lag(vr)
   G=[lag([(dot(f,g0(z,v))-sc(i,z)-ell(z)*w)/v for z,v,w in zip(zr,vr,ws)])for i,(f,ell)in enumerate(zip(cr,L))]
   theta=W(e)/t; nu=-W(3)*iv(2)*t*t*pp(2*t)
   FF=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
   M=lag([(FF(t*z)-nu*(z-theta)*w)/v for z,v,w in zip(zr,vr,ws)])
   assert FF(t*a)==0
   # Cauchy hull for the two as yet unknown clean sites; monic in C.
   PR=W(1-e); Fr=FF(1-C); Q1=Fr//(C-PR)
   assert Fr%(C-PR)==0
   Lo=sum((Fr[i]*sum((C**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fr-W(1))//C*iv(42)
   E4=(C-1)*(C-1+2*t)*(C-1+s*t)*(C-1+a*t)
   H0=C*C*(C-PR)*Lo*E4%Q1;H1=C*H0%Q1;H2=C*C*H0%Q1
   det=H0[3]*H1[4]-H0[4]*H1[3]
   if det==0: count['Cauchy singular']+=fac.degree()
   else:
    u0=(H0[3]*H2[4]-H0[4]*H2[3])/det;v0=(H1[3]*H2[4]-H1[4]*H2[3])/det
    hull=((1-t*C)**2-u0*(1-t*C)+v0)/(t*t)
    assert hull.degree()==2
   for status in ('clean','raw'):
    v=Z([])if status=='clean'else Vu
    wanted=[sc(i,C)+v*h for i,h in enumerate(G)]+[FF(t*C)-v*M]
    lam=L+[-nu*(C-theta)] # all row inputs f - lam u, last f=0
    rhs=[d-(v*h)for d,h in zip(base0(C,v),G)]+[-nu*(C-theta)*(-w0(C,v))-wanted[-1]]
    extras=[]
    for zz,vv0,ww in zip(xall[-2:],vall[-2:],wall[-2:]):
     sa=add(zz,vv0,ww)+[nu*(C-theta)*dU(zz,vv0)]
     extras.append(sa)
    top=[[Z([z])for z in r0]+[gg]for r0,gg in zip(original_inputs,g0(C,v))]
    for f,l,to in zip(original_higher+[[W(0)]*7],lam,wanted):
     top.append([a-l*d for a,d in zip(f,drives)]+[to])
    for j in range(5):
     i=next(i for i in range(j,5)if top[i][j]!=0)
     top[i],top[j]=top[j],top[i]; de=top[j][j][0]
     for i in range(j+1,9):
      k=top[i][j]/de;top[i]=[a-k*b for a,b in zip(top[i],top[j])]
    assert all(top[i][5:]==[ex[i-5]for ex in extras]+[-rhs[i-5]] for i in range(5,9))
    def dt3(A,B,C):
     return A[0]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[1]-B[1]*C[0])
    dm=[dt3(*(list(x[i]for i in ids)for x in (rhs,*extras))) for ids in combinations(range(4),3)]
    if status=='clean':
     if det==0:continue
     gd=hull
     for x in dm: gd=gd.gcd(x)
     count['clean',gd.degree()]+=fac.degree()
    else:
     div=prod(C-a for a in zr)
     ss=[]
     for x in dm:
      quo,rem=divmod(x,div); assert rem==0
      ss.append(quo)
     gd=ss[0]
     for x in ss[1:]: gd=gd.gcd(x)
     count['raw',max(x.degree()for x in ss),gd.degree()]+=fac.degree()
 assert dict(count)=={('degree',14,11,0):20,'fresh':220,('clean',0):220,('raw',3,0):220},count
 print(f"prime {p}: 20 guarded degree-eleven projections, 220 exact original prefixes, all clean and raw tenth rows excluded")

for p in (1697,1609):
 modular(p)
