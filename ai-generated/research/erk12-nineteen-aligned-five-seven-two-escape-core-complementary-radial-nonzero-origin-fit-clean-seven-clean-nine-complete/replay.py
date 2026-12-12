
import sympy as sp
S,x,r,v=sp.symbols('S x r v')
q=sp.Rational
X=[1,2,2,S,S];V=[1,-4,0,S*S*(2-S),0]
W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
bb=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
gg=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),(1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
Mi=sp.Matrix.hstack(*(bb(a,b)for a,b in zip(X,V))).inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
w=lambda a,b:sp.factor((wc*gg(a,b))[0])
dev=sp.factor((r-1)*v-(wc*bb(r,v))[0])
G=[];E=[]
for f,ff,model in [([a**5 for a in X],r**5,x**6/6),
                    ([a*a*b for a,b in zip(X,V)],r*r*v,sp.S.Zero),
                    (W,w(r,v),sp.S.Zero)]:
 c=sp.Matrix([f])*Mi
 a=lambda x,v:sp.factor((c*gg(x,v))[0])
 l2=(a(2,0)-model.subs(x,2))/W[2]
 ls=(a(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*l2+(x-2)*ls)/(S-2))
 G.append(sp.factor(a(x,0)-model-w(x,0)*L))
 E.append(sp.factor(ff-(c*bb(r,v))[0]-dev*L))
p=[sp.factor(u.subs(x,r))for u in G]
a=[sp.factor(u.subs({x:r,v:0}))for u in E]
b=[sp.factor(sp.diff(u,v).subs(x,r))for u in E]
det=sp.factor(a[1]*b[2]-a[2]*b[1])
tu=sp.factor((-p[1]*b[2]+p[2]*b[1])/det)
zeta=sp.factor((p[1]*a[2]-p[2]*a[1])/det)
V8=sp.factor(zeta/tu)

B0=(2*S-5)*r-(S-2)*(3*S-5)
H0=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
T0=3*S*S-15*S+20
GN=-9*S**3*r+18*S**3+6*S*S*r*r+21*S*S*r-66*S*S-18*S*r*r+8*S*r+60*S+8*r*r-20*r
VN=-r*r*(-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S
        -24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r)
assert sp.cancel(V8-VN/GN)==0
assert sp.cancel(tu-r*GN/(12*S*(r-1)*B0))==0
assert sp.cancel(w(r,0)+tu*dev+r**3*T0*H0/(12*S*B0))==0
assert sp.cancel(det-6*S*r*(r-S)**2*(r-2)**2*(r-1)*B0/T0)==0
assert [sp.factor(u.subs(r,0))for u in E]==[0,2*S*v,2*S*v]
assert dev.subs(r,0)==0 and sp.cancel(w(0,v)-v*(15*S+7)/6)==0
g=[u.subs(r,x) for u in [GN]][0]
assert sp.cancel(G[0]-x*x*(x-2)*(x-S)*g/(12*T0))==0
assert sp.cancel(w(r,0)-(-15*S*r**4+60*S*r**3-60*S*r*r+12*r**5-45*r**4+40*r**3)/12)==0
q3={S:3,x:4,r:4}
assert [a.subs(q3)for a in G]==[0,-32,-32]
assert [a.subs(q3)for a in E]==[0,112+2*v,112+2*v]
assert dev.subs(q3)==-120 and w(4,0).subs(q3)==sp.Rational(112,3)
print('Actual paired V8 and isolated origin donor identities, with the true singular branch.',flush=True)

from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('S','t','r'));S,t,r=C.gens();o=C.constant(0);one=C.constant(1)
def dv(f,g):
 q,m=divmod(f,g);assert m==0;return q
def ds(v):
 return [(v.degrees()if sum(v.degrees())>17 else str(v),m)for v,m in v.factor()[1]]
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
T=3*S*S-15*S+20
B=(2*S-5)*r-(S-2)*(3*S-5)
H=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
G=-9*S**3*r+18*S**3+6*S*S*r*r+21*S*S*r-66*S*S-18*S*r*r+8*S*r+60*S+8*r*r-20*r
V=-r*r*(-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S
        -24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r)
k=-3*D(2*t)/4
W0=(-15*S*r**4+60*S*r**3-60*S*r*r+12*r**5-45*r**4+40*r**3)/12
Wv=(-15*S*r+30*S+12*r*r-33*r+14)/12
P0=(3*r*r+3*r-14)/12
P2=k*(S-1)*P0+(D(t)+2*k/3)*(r-2)*(r-S)
L=dv(16*D(S*t)-S**3*T*D(2*t),S-2)
X=16*S*B*D(r*t)-r**3*T*H*D(2*t)
Y=G*(S-1)*(D(r*t)-k*W0)-V*(P2+(S-1)*k*Wv)


X0=dv(X,r-2);Y0=dv(dv(Y,r-2),r-1)
assert X0.compose(S,t,S)%L==0 and Y0.compose(S,t,S)%L==0
X=dv(X0-X0.compose(S,t,S),r-S)
Y=dv(Y0-Y0.compose(S,t,S),r-S)
assert X.degrees()==(6,5,4) and Y.degrees()==(7,5,4)
NN=dv(X.resultant(Y,'r'),S)
J=L.resultant(NN,'t')
[J0]=[q for q,m in J.factor()[1]if q.degrees()==(138,0,0) and m==1]
assert J.degrees()==(250,0,0)
q,rr=divmod(J,J0*(S-3)**5*(3*S-5)**5*(9*S*S-46*S+60)**5*(S-2)**9*(S-4)**15*(S-1)**20*S**48)
assert rr==0 and q.degrees()==(0,0,0)
L4=L.compose(4*one,t,r);assert L4.degrees()==(0,4,0)
assert L4.gcd(NN.compose(4*one,t,r)).degrees()==(0,0,0)
import sympy as sp
u,z=sp.symbols('t r')
def sy(q,S0):
 return sum(sp.Rational(int(a.numerator),int(a.denominator))*S0**int(i)*u**j*z**l
            for (i,j,l),a in q.to_dict().items())
for S0 in (sp.Rational(3),sp.Rational(5,3)):
 l=sp.Poly(sy(L,S0),u,domain=sp.QQ)
 assert l.is_irreducible and l.degree()==5
 r0=sp.CRootOf(l.as_expr(),u,0)
 K=sp.QQ.algebraic_field(r0)
 uu=K.convert(r0)
 def pr(f):
  p={}
  for (i,j,l),a in f.to_dict().items():
   p[(int(l),)]=p.get((int(l),),K.zero)+K.convert(sp.Rational(int(a.numerator),int(a.denominator))*S0**int(i))*uu**int(j)
  return sp.Poly.from_dict(p,z,domain=K)
 g=sp.gcd(pr(X),pr(Y))
 gd=pr(r*(r-1)*(r-2)*(r-S)*G*B)
 assert g.degree()==1 and sp.gcd(g,gd).degree()==1
 if S0==3:
  DD=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
  kb=-3*DD(2*uu)/4
  assert kb!=K.zero
  ww9=DD(4*uu)/kb
  tu=(112*K.one/3-ww9)/120
  assert tu!=K.zero
  vv=(16*K.one)/tu-56
  # w_base(4, v) takes the checked literal old donor true driver at the singular pair.
  def e0(q8):
   return sum((K.convert(sp.Rational(int(a.numerator),int(a.denominator))*S0**int(i)*4**int(l))*uu**int(j)
               for (i,j,l),a in q8.to_dict().items()),K.zero)
  ww8=e0(W0)+vv*e0(Wv)
  mark=DD(4*uu)-vv*e0(P2)/(K.convert(S0)-1)-kb*ww8
  assert vv!=K.zero and mark!=K.zero

MO=dv(D(r*t)-k*W0,r-2)
assert MO.compose(S,t,S)%L==0
MO=dv(MO-MO.compose(S,t,S),r-S)
NO=G.resultant(MO,'r')
JO=L.resultant(NO,'t')
[JO0]=[v for v,m in JO.factor()[1]if v.degrees()==(68,0,0) and m==1]
q,rr=divmod(JO,JO0*S**10*(S-2)**2)
assert JO.degrees()==(80,0,0) and rr==0 and q.degrees()==(0,0,0) and JO0.compose(4*one,t,r)!=0
P_ORIGIN=(k*(S-1)*(-14)/12+(D(t)+2*k/3)*2*S)+(S-1)*k*(30*S+14)/12
print('Exact guarded clean9 scale projections: paired 138, origin-donor 68, with all exceptional paired scales checked.',flush=True)

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq
from math import prod
from itertools import combinations
prime=1609
U=fmpz_mod_poly_ctx(prime)
def cmod(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def redj(f):return U([cmod(f.to_dict().get((i,0,0),fmpq(0)))for i in range(f.degrees()[0]+1)])

def verify(Jt,Nt,Pr,Qr,origin_flag,ndeg):
 j=redj(Jt)
 assert j.degree()==ndeg and j.gcd(j.derivative()).degree()==0
 count=0
 for f,m in j.factor()[1]:
  assert m==1
  F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
  Z=fq_default_poly_ctx(F);a=F.gen();x=Z.gen()
  def ev(q,id,t0=None,r0=None):
   Sps=[a**i for i in range(q.degrees()[0]+1)]
   Tps=[t0**i for i in range(q.degrees()[1]+1)] if t0 is not None else [F(1)]*(q.degrees()[1]+1)
   Rps=[r0**i for i in range(q.degrees()[2]+1)] if r0 is not None else [F(1)]*(q.degrees()[2]+1)
   o=[F(0)]*(q.degrees()[id]+1)
   for v,c in q.to_dict().items():o[v[id]]+=F(cmod(c))*Sps[v[0]]*Tps[v[1]]*Rps[v[2]]
   return Z(o)
  ll,nn=ev(L,1),ev(Nt,1)
  gt=ll.gcd(nn)
  assert ll.degree()==5 and gt.degree()==1
  t0=-gt[0]/gt[1]
  Aq,Bq=ev(Pr,2,t0),ev(Qr,2,t0)
  g=Aq.gcd(Bq)
  assert max(Aq.degree(),Bq.degree())==(3 if origin_flag else 4) and g.degree()==1
  r9=-g[0]/g[1];r8=F(0)if origin_flag else r9
  assert t0!=0 and a not in (0,1,2,4) and r9 not in (0,2,a)
  if origin_flag:
   ko=ev(P_ORIGIN,1)(t0);assert ko!=0
   h8=-(a-1)/ko
  else:
   assert r9!=1 and ev(B,2,t0)(r9)!=0 and ev(G,2,t0)(r9)!=0 and ev(V,2,t0)(r9)!=0
   h8=ev(V,2,t0)(r9)/ev(G,2,t0)(r9)
  assert h8!=0
  vzero=lambda xx:xx*((a-4)*xx*xx+6*xx-2*a)/(2-a)
  eta=(h8-vzero(r8))/((r8-1)*(r8-2)*(r8-a))
  vfit=lambda xx:vzero(xx)+eta*(xx-1)*(xx-2)*(xx-a)
  frac=lambda n,m:F(n)/m
  Fd=lambda yy:132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1
  oldX=[F(1),F(2),F(2),a,a]
  oldV=[F(1),F(-4),F(0),a*a*(2-a),F(0)]
  Tn=3*a*a-15*a+20
  oldW=[F(0),F(0),-frac(4,3),a*a*(a-1)*(3*a-7)/3,-a**3*Tn/12]
  bb=lambda yy,v:[yy,yy*yy,yy**3,v,yy**4+frac(1,5)*(yy-1)*v]
  gg=lambda yy,v:[frac(1,2)*(yy*yy-v),frac(1,3)*(yy**3-v),frac(1,4)*(yy**4+(yy-2)*v),(1-yy)*v,
                 frac(1,5)*(yy**5+v*(yy*yy+yy-3))]
  MM=[list(a) for a in zip(*(bb(z,v)for z,v in zip(oldX,oldV)))]
  for i in range(5):MM[i]+=[F(j==i)for j in range(5)]
  for col in range(5):
   j=next(i for i in range(col,5) if MM[i][col]!=0)
   MM[j],MM[col]=MM[col],MM[j]
   z=MM[col][col]
   MM[col]=[v/z for v in MM[col]]
   for i in range(5):
    if i!=col:
     k=MM[i][col]
     MM[i]=[u-k*v for u,v in zip(MM[i],MM[col])]
  MI=[a[5:]for a in MM]
  dot=lambda a,b:sum((u*v for u,v in zip(a,b)),F(0))
  coeff=lambda f:[dot(f,[q[j]for q in MI])for j in range(5)]
  uu=coeff([(z-1)*v for z,v in zip(oldX,oldV)])
  Wb=lambda yy,v:dot(uu,gg(yy,v))
  assert r8 not in (1,2,a) and vfit(r8)==h8
  w8=Wb(r8,h8)
  u8=(r8-1)*h8-dot(uu,bb(r8,h8))
  u9=-dot(uu,bb(r9,F(0)))
  FF=[coeff(q)for q in [[z**5 for z in oldX],[z*z*v for z,v in zip(oldX,oldV)],oldW]]
  sc=lambda j,yy:yy**6/6 if j==0 else yy*0
  LL=[]
  for j,cg in enumerate(FF):
   l2=(dot(cg,gg(F(2),F(0)))-sc(j,F(2)))/oldW[2]
   lS=(dot(cg,gg(a,F(0)))-sc(j,a))/oldW[4]
   LL.append((l2*(a-x)+lS*(x-2))/(a-2))
  feats8=[r8**5,r8*r8*h8,w8]
  E8=[feats8[j]-dot(FF[j],bb(r8,h8))-LL[j](r9)*u8 for j in range(3)]
  D9=[dot(FF[j],gg(r9,F(0)))-sc(j,r9)-LL[j](r9)*Wb(r9,F(0))for j in range(3)]
  idx=1 if origin_flag else 0
  assert E8[idx]!=0
  tau=-D9[idx]/E8[idx]
  assert tau!=0 and all(v+tau*w==0 for v,w in zip(D9,E8))
  W9=Wb(r9,F(0))+tau*u8
  k0=-frac(3,4)*Fd(2*t0)
  assert k0!=0 and k0*W9==Fd(r9*t0)
  zs=[F(1),F(2),a,r8];vs=[F(1),F(-4),a*a*(2-a),h8]
  ws=[F(0),F(0),oldW[3],w8]
  def lag(vals):
   return sum((v*prod((x-b)/(c-b)for b in zs if b!=c)for c,v in zip(zs,vals)),Z(0))
  Pm=lag([(Fd(t0*vv)-k0*w)/v for vv,w,v in zip(zs,ws,vs)])
  assert Pm.degree()<=2 and h8*Pm(r8)+k0*w8==Fd(t0*r8)
  PP=[]
  for j,cg in enumerate(FF):
   PP.append(lag([(dot(cg,gg(z,v))-sc(j,z)-LL[j](z)*w)/v for z,v,w in zip(zs,vs,ws)]))
  extra=[]
  for za,va,wa,du in [(r8,h8,w8,u8),(r9,F(0),W9,u9)]:
   frow=[za**5,za*za*va,wa]
   extra.append([frow[j]-dot(FF[j],bb(za,va))-LL[j]*du for j in range(3)]+[Z(k0*du)])
  for raw in (False,True):
   Vx=vfit(x)if raw else Z(0)
   wb=Wb(x,Vx)
   base0=[dot(FF[j],gg(x,Vx))-sc(j,x)-LL[j]*wb-Vx*PP[j]for j in range(3)]
   base0.append(k0*wb+Vx*Pm-Fd(t0*x))
   cut=prod(x-z for z in (zs if raw else[F(2),a,r9]))
   # Independently assemble the original seven-tap system.
   zs7=oldX+[r8,r9];vs7=oldV+[h8,F(0)];ws7=oldW+[w8,W9]
   rows=[list(q)+[rhs]for q,rhs in zip(zip(*(bb(s,v)for s,v in zip(zs7,vs7))),gg(x,Vx))]
   u7=[(s-1)*v for s,v in zip(zs7,vs7)]
   feats=[[s**5 for s in zs7],[s*s*v for s,v in zip(zs7,vs7)],ws7]
   for j in range(3):
    rows.append([fval-LL[j]*uval for fval,uval in zip(feats[j],u7)]+[sc(j,x)+Vx*PP[j]])
   rows.append([k0*uval for uval in u7]+[Fd(t0*x)-Vx*Pm])
   for j in range(5):
    i=next(i for i in range(j,5)if rows[i][j]!=0)
    rows[i],rows[j]=rows[j],rows[i]
    aij=rows[j][j]
    for i in range(j+1,len(rows)):
     d1=rows[i][j]/aij
     rows[i]=[v-d1*w for v,w in zip(rows[i],rows[j])]
     assert rows[i][j]==0
   for i in range(4):
    assert rows[5+i][5]==extra[0][i] and rows[5+i][6]==extra[1][i] and rows[5+i][7]==-base0[i]
   Ds=[]
   for i,j,k in combinations(range(4),3):
    c1,c2=extra
    g3=base0[i]*(c1[j]*c2[k]-c1[k]*c2[j])-base0[j]*(c1[i]*c2[k]-c1[k]*c2[i])+base0[k]*(c1[i]*c2[j]-c1[j]*c2[i])
    v,w=divmod(g3,cut)
    assert w==0
    Ds.append(v)
   assert [u.degree()for u in Ds]==([3,2,2,2] if raw else [4,3,3,3])
   gg0=Ds[0]
   for y in Ds[1:]:gg0=gg0.gcd(y)
   assert gg0.degree()==0
  count+=f.degree()
 assert count==ndeg
 return count

assert verify(J0,NN,X,Y,False,138)==138
assert verify(JO0,NO,G,MO,True,68)==68
print('All 206 distinct scale residues fail both tenth statuses in the original augmented matrix.',flush=True)
