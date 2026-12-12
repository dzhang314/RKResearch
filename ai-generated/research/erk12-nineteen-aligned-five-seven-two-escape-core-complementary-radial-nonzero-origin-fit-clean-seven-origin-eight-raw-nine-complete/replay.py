
import sympy as sp
S,x,r,h=sp.symbols("S x r h")
Q=sp.Rational
sig=[1,2,2,S,S];f=lambda x:x*x*(2-x)
V=[1,-4,0,f(S),0]
T=3*S*S-15*S+20
W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(sig,V)));Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(sig,V)]])*Mi
Wb=lambda a,b:sp.factor((wc*rhs(a,b))[0])
U=(x-1)*(x-2)*(x-S);U_r=U.subs(x,r)
R=x*((S-4)*x*x+6*x-2*S)/(2-S)+h*U
Rr=R.subs(x,r)
raw=[sp.S.One,sp.Integer(2),S]
def lag(zs,vs):return sp.factor(sum(v*sp.prod((x-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vs)))
D=[];E=[];wdev=sp.factor((r-1)*Rr-(wc*base(r,Rr))[0])
assert wdev/U_r==-5*r or sp.cancel(wdev/U_r)==-5*r
for F,fr,model in [([a**5 for a in sig],r**5,x**6/6),([a*a*b for a,b in zip(sig,V)],r*r*Rr,sp.S.Zero),(W,Wb(r,Rr),sp.S.Zero)]:
 c=sp.Matrix([F])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2];LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*L2+(x-2)*LS)/(S-2))
 G=sp.factor(adv(x,R)-model-Wb(x,R)*L)
 PF=lag(raw,[sp.cancel(G.subs(x,a)/R.subs(x,a))for a in raw])
 D0=sp.factor((G-R*PF)/U)
 A=sp.factor((D0*Rr-D0.subs(x,r)*R)/(x-r))
 B=sp.factor((fr-(c*base(r,Rr))[0]-wdev*L)/U_r)
 D.append(A);E.append(B)


sF0=-9*S**4*x*x+69*S**3*x*x-24*S**3*x-176*S*S*x*x+92*S*S*x+168*S*x*x-96*S*x-32*x*x
sF1=-9*S**5*x+18*S**5+9*S**4*x*x+39*S**4*x-114*S**4-57*S**3*x*x-14*S**3*x+256*S**3+(128*S*S-112*S+24)*x*x+(-144*S*S+200*S-48)*x-224*S*S+48*S
assert sp.cancel(D[0].subs(r,0)-h*S*(sF0+h*sF1)/(6*(S-2)*T))==0
assert sp.cancel((D[1]-D[2]+6*D[0]).subs(r,0))==0
assert [sp.factor(e.subs(r,0))for e in E]==[0,2*S*h,2*S*h]
assert wdev.subs(r,0)==0
assert sp.cancel(Wb(0,-2*S*h)-(-2*S*h)*(15*S+7)/6)==0
print('The original raw-origin donor gives one guarded quadratic and a zero input-driver rebate.',flush=True)

from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('S','t','x'));S,t,x=C.gens();o=C.constant(0);one=C.constant(1)
def dv(f,g):
 q,m=divmod(f,g);assert m==0;return q
def ds(v):return [(v.degrees()if sum(v.degrees())>20 else str(v),m)for v,m in v.factor()[1]]
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
T=3*S*S-15*S+20
k=-3*D(2*t)/4
W0=(-15*S*x**4+60*S*x**3-60*S*x*x+12*x**5-45*x**4+40*x**3)/12
W1=(-15*S*x+30*S+12*x*x-33*x+14)/12
P2=k*(S-1)*(3*x*x+3*x-14)/12+(D(t)+2*k/3)*(x-2)*(x-S)
L=dv(16*D(S*t)-S**3*T*D(2*t),S-2)
U=(x-1)*(x-2)*(x-S)
C0=P2.compose(S,t,o)+(S-1)*k*W1.compose(S,t,o)
d0=2*S*C0
P=(2-S)*(S-1)*d0*(D(t*x)-k*W0)-(P2+(S-1)*k*W1)*(d0*x*((S-4)*x*x+6*x-2*S)+(2-S)*(S-1)*U)
F=dv(P,x*(x-1)*(x-2))
assert F.compose(S,t,S)%L==0
F=dv(F-F.compose(S,t,S),x-S)
F0=-9*S**4*x*x+69*S**3*x*x-24*S**3*x-176*S*S*x*x+92*S*S*x+168*S*x*x-96*S*x-32*x*x
F1=-9*S**5*x+18*S**5+9*S**4*x*x+39*S**4*x-114*S**4-57*S**3*x*x-14*S**3*x+256*S**3+(128*S*S-112*S+24)*x*x+(-144*S*S+200*S-48)*x-224*S*S+48*S
G=d0*F0+(S-1)*F1
N=F.resultant(G,'x')

K0=16*D(t)+(7-15*S)*D(2*t)
assert 8*C0==S*K0
NN=dv(N,S*(S-2)*K0**2)
J=L.resultant(NN,'t')
[J0]=[v for v,m in J.factor()[1]if v.degrees()==(74,0,0) and m==1]
q1,m1=divmod(J,J0*S**35*(S-2)*(S-1)**15)
assert m1==0 and q1.degrees()==(0,0,0) and J.degrees()==(125,0,0)
assert F.degrees()==(6,10,1) and G.degrees()==(7,5,2) and J0.compose(4*one,t,x)!=0
print('The exact guarded raw ninth projection has full degree 74.',flush=True)
degrees={}

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq
QF=F
r=x
for p in (1609,):
 U=fmpz_mod_poly_ctx(p)
 def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,p)%p
 def jred(f):return U([cv(f.to_dict().get((i,0,0),fmpq(0))) for i in range(f.degrees()[0]+1)])
 j=jred(J0);Sbad=cbs=[];jhold=j.degree()==74 and j.gcd(j.derivative()).degree()==0
 assert jhold
 ff=j.factor()[1]
 data={}
 fbad=[]
 for f,m in ff:
  F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
  Z=fq_default_poly_ctx(F);a=F.gen();u=Z.gen()
  def sp(q,id,t0=None,r0=None):
   Sps=[a**i for i in range(q.degrees()[0]+1)]
   Tps=[t0**i for i in range(q.degrees()[1]+1)] if t0 is not None else [F(1)]*(q.degrees()[1]+1)
   Rps=[r0**i for i in range(q.degrees()[2]+1)] if r0 is not None else [F(1)]*(q.degrees()[2]+1)
   o=[F(0)]*(q.degrees()[id]+1)
   for v,c in q.to_dict().items():o[v[id]]+=F(cv(c))*Sps[v[0]]*Tps[v[1]]*Rps[v[2]]
   return Z(o)
  ll,nn=sp(L,1),sp(N,1)
  gt=ll.gcd(nn)
  assert ll.degree()==5 and gt.degree()==1 and m==1
  t0=-gt[0]/gt[1]
  Qq,Mm=sp(G,2,t0),sp(QF,2,t0)
  g=Qq.gcd(Mm)
  assert Mm.degree()==1 and g.degree()==1
  r0=-g[0]/g[1]

  dd=D(2*t)
  D2=sp(dd,1)(t0);D3=sp(D(S*t),1)(t0);D8=sp(D(r*t),2,t0)(r0)
  assert all(v!=0 for v in (t0,D2,D3,D8)) and a not in (0,1,2,3,4) and r0 not in (0,1,2,a)
  assert sp(d0,1)(t0)!=0
  x=Z.gen()
  frac=lambda n,m:F(n)/m
  Fd=lambda yy: 132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1
  h8=-(a-1)/(sp(d0,1)(t0)/(2*a))
  vreg=lambda yy:yy*((a-4)*yy*yy+6*yy-2*a)/(2-a)
  eta=h8/(-2*a)
  vfit=lambda yy:vreg(yy)+eta*(yy-1)*(yy-2)*(yy-a)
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
  assert vfit(F(0))==h8
  w8=Wb(F(0),h8)
  u8=-h8-dot(uu,bb(F(0),h8)); assert u8==0
  u9=-dot(uu,bb(r0,F(0)))
  FF=[coeff(q)for q in [[z**5 for z in oldX],[z*z*v for z,v in zip(oldX,oldV)],oldW]]
  sc=lambda j,yy:yy**6/6 if j==0 else yy*0
  LL=[]
  for j,cg in enumerate(FF):
   l2=(dot(cg,gg(F(2),F(0)))-sc(j,F(2)))/oldW[2]
   lS=(dot(cg,gg(a,F(0)))-sc(j,a))/oldW[4]
   LL.append((l2*(a-x)+lS*(x-2))/(a-2))
  test8=[F(0),F(0),w8]
  E8=[test8[j]-dot(FF[j],bb(F(0),h8))-LL[j](r0)*u8 for j in range(3)]
  assert E8==[F(0),2*a*h8,2*a*h8]
  k0=-frac(3,4)*D2
  zs=[F(1),F(2),a,F(0)];vs=[F(1),F(-4),a*a*(2-a),h8]
  ws=[F(0),F(0),oldW[3],w8]
  from math import prod
  from itertools import combinations
  def lag(vals):
   return sum((v*prod((x-b)/(c-b)for b in zs if b!=c)for c,v in zip(zs,vals)),Z(0))
  Pm=lag([(Fd(t0*vv)-k0*w)/v for vv,w,v in zip(zs,ws,vs)])
  assert Pm.degree()<=2 and h8*Pm(F(0))+k0*w8==Fd(F(0))
  PP=[]
  for j,cg in enumerate(FF):
   PP.append(lag([(dot(cg,gg(z,v))-sc(j,z)-LL[j](z)*w)/v for z,v,w in zip(zs,vs,ws)]))
  h9=vfit(r0);assert h9!=0
  D9=[dot(FF[j],gg(r0,h9))-sc(j,r0)-LL[j](r0)*Wb(r0,h9)-h9*PP[j](r0)for j in range(3)]
  tau=-D9[1]/E8[1]
  assert all(v+tau*w==0 for v,w in zip(D9,E8))
  W9=Wb(r0,h9)+tau*u8
  assert h9*Pm(r0)+k0*W9==D8
  u9=(r0-1)*h9-dot(uu,bb(r0,h9))
  extra=[]
  for za,va,wa,du in [(F(0),h8,w8,u8),(r0,h9,W9,u9)]:
   frow=[za**5,za*za*va,wa]
   extra.append([frow[j]-dot(FF[j],bb(za,va))-LL[j]*du for j in range(3)]+[Z(k0*du)])
  for raw in (False,True):
   Vx=vfit(x)if raw else Z(0)
   p0=Vx
   wb=Wb(x,Vx)
   base0=[dot(FF[j],gg(x,Vx))-sc(j,x)-LL[j]*wb-Vx*PP[j]for j in range(3)]
   base0.append(k0*wb+p0*Pm-Fd(t0*x))
   cut=prod(x-z for z in (zs+[r0] if raw else [F(2),a]))
   # Independently assemble the full original system, without pre-eliminating driver rows.
   zs7=oldX+[F(0),r0];vs7=oldV+[h8,h9];ws7=oldW+[w8,W9]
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
   gh=Ds[0]
   for fs in Ds[1:]:gh=gh.gcd(fs)
   assert [u.degree()for u in Ds]==([2,1,1,1]if raw else[5,4,4,4]) and gh.degree()==0
   degrees[raw]=degrees.get(raw,0)+f.degree()
assert degrees=={False:74,True:74}
print('All 74 residue degrees: original tenth-row matrices agree and both statuses have constant gcd.',flush=True)
