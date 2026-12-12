
import sympy as sp
S,x,r=sp.symbols("S x r")
Q=sp.Rational
sig=[1,2,2,S,S]
f=lambda x:x*x*(2-x)
V=[1,-4,0,f(S),0]
T=3*S*S-15*S+20
W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(sig,V)));Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(sig,V)]])*Mi
Wb=lambda a,b:sp.factor((wc*rhs(a,b))[0])
R=x*((S-4)*x*x+6*x-2*S)/(2-S)
Rr=R.subs(x,r);P=sp.cancel(R/x);U=(x-1)*(x-2)*(x-S)
raw=[sp.S.One,sp.Integer(2),S]
def lag(zs,vs):return sp.factor(sum(v*sp.prod((x-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vs)))
D=[];E=[];Dclean=[];wdev=sp.factor((r-1)*Rr-(wc*base(r,Rr))[0])
for F,fr,model in [([a**5 for a in sig],r**5,x**6/6),([a*a*b for a,b in zip(sig,V)],r*r*Rr,sp.S.Zero),(W,Wb(r,Rr),sp.S.Zero)]:
 c=sp.Matrix([F])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2];LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*L2+(x-2)*LS)/(S-2))
 Dclean.append(sp.factor(adv(x,0)-model-Wb(x,0)*L))
 G=sp.factor(adv(x,R)-model-Wb(x,R)*L)
 PF=lag(raw,[sp.cancel(G.subs(x,a)/R.subs(x,a))for a in raw])
 D0=sp.factor((G-R*PF)/(x*U))
 A=sp.factor((D0*P.subs(x,r)-D0.subs(x,r)*P)/((x-r)*P.subs(x,r)))
 B=sp.factor(fr-(c*base(r,Rr))[0]-wdev*L)
 D.append(A);E.append(B)


from itertools import combinations
guard=r*(r-1)*(r-2)*(r-S)
fs=[sp.factor(sp.cancel((D[i]*E[j]-D[j]*E[i])/guard).as_numer_denom()[0])for i,j in combinations(range(3),2)]
rr=[sp.resultant(fs[i],fs[j],x)for i,j in combinations(range(3),2)]
fac=[sp.factor_list(q)[1]for q in rr]
A=[v for v,m in fac[0]if sp.degree(v,r)==2 and sp.degree(v,S)==5][0]
guard=(S-2)*S*(r-S)*(3*S*S-13*S+16)*P.subs(x,r)
B=[]
for z in rr:
 q=sp.cancel(z/A)
 while 1:
  u=sp.gcd(q,sp.together(guard).as_numer_denom()[0])
  if sp.Poly(u,S,r).total_degree()==0:break
  q=sp.cancel(q/u)
 B.append(sp.factor(q))


# Those are the original receiver columns at the paired clean read, no limit formula.
Ts=3*S*S-15*S+20
BS=(2*S-5)*r-(S-2)*(3*S-5)
HS=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
tauc=sp.cancel(-Dclean[0].subs(x,r)/E[0].subs(x,r))
assert sp.cancel((Wb(r,sp.S.Zero)+tauc*wdev)+r**3*Ts*HS/(12*S*BS))==0
case={S:3,r:4,x:4}
assert [a.subs(case) for a in Dclean]==[0,-32,-32]
assert [a.subs(case) for a in E]==[0,96,96] and wdev.subs(case)==-120
assert Wb(r,sp.S.Zero).subs(case)==sp.Rational(112,3)

# Exact raw-ninth projections. All removed real factors are justified in the proof.
assert all(sp.degree(v,x)==2 for v in fs)
A0=(3*S**5*r**2-18*S**5*r-6*S**5-26*S**4*r**2+152*S**4*r+14*S**4+
    97*S**3*r**2-452*S**3*r+4*S**3-206*S**2*r**2+596*S**2*r-24*S**2+
    228*S*r**2-296*S*r-96*r**2)
assert A==A0 or A==-A0
rr2=[sp.resultant(B[i],B[j],r)for i,j in combinations(range(3),2)]
norm=lambda q:sp.Poly(q,S,domain=sp.QQ).monic()
assert norm(sp.gcd(sp.gcd(rr2[0],rr2[1]),rr2[2]))==norm(S**4*(S-2)**21*T**2)
assert all(sp.fraction(sp.cancel(f.subs(x,r)/A))[1]==1 for f in fs)
LL=[sp.cancel((f-f.subs(x,r))/(x-r))for f in fs]
assert all(sp.degree(v,x)==1 and sp.fraction(v)[1]==1 for v in LL)
RR=[sp.resultant(LL[i],LL[j],x)for i,j in combinations(range(3),2)]
QQ=[sp.resultant(v,A,r)for v in RR]
D4=3*S**4-23*S**3+74*S**2-132*S+96
D6=81*S**6-882*S**5+3749*S**4-7482*S**3+5908*S**2+1232*S-3200
assert norm(sp.gcd(sp.gcd(QQ[0],QQ[1]),QQ[2]))==norm(
          S**6*(S-2)**8*(S-1)*(3*S**2-13*S+16)*D4*D6)
for pp,wanted in ((D4,0),(D6,1)):
 assert sp.Poly(pp,S).is_irreducible
 q=sp.CRootOf(pp,S,0)
 K=sp.QQ.algebraic_field(q)
 aa=K.convert(q)
 def pol_r(f,as_var=r,rs=None):
  g={}
  for (i,j,l),v in sp.Poly(f,S,r,x).terms():
   if as_var==r:
    assert l==0
    key=(j,);cc=K.convert(v)*aa**i
   else:
    key=(l,);cc=K.convert(v)*aa**i*rs**j
   g[key]=g.get(key,K.zero)+cc
  return sp.Poly.from_dict(g,as_var,domain=K)
 p1=pol_r(A)
 assert p1.degree()==wanted+1
 lp=p1
 for tt in RR:lp=sp.gcd(lp,pol_r(tt))
 assert lp.degree()==wanted
 if wanted==0: continue
 r0=-lp.rep.nth(0)/lp.rep.nth(1)
 gp=sp.gcd(sp.gcd(pol_r(LL[0],x,r0),pol_r(LL[1],x,r0)),pol_r(LL[2],x,r0))
 assert gp.degree()==1
 x0=-gp.rep.nth(0)/gp.rep.nth(1)
 assert all((aa-4)*v*v+6*v-2*aa==K.zero for v in (r0,x0))
print('Actual raw9 impossible: exact diagonal factor, quartic constant gcd, sextic zero-fit reconstruction.',flush=True)

from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('S','t','r'));S,t,r=C.gens();o=C.constant(0);one=C.constant(1)
def df(v):return [(q.degrees()if sum(q.degrees())>20 else str(q),m)for q,m in v.factor()[1]]
D=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
T=3*S*S-15*S+20
Q=(3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S
B=(2*S-5)*r-(S-2)*(3*S-5)
H=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
L,rr=divmod(16*D(S*t)-S**3*T*D(2*t),S-2);assert rr==0
M=16*S*B*D(r*t)-r**3*T*H*D(2*t)
N=Q.resultant(M,'r')

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq
[NN]=[q for q,m in N.factor()[1]if q.degrees()[1]>0 and m==1]
assert NN.degrees()==(13,10,0) and N.degrees()==(22,10,0)
E0=S**2*(S-1)*(S-2)**2*(S-3)*(3*S-5)*(9*S*S-46*S+60)
q0,v0=divmod(N,E0*NN);assert v0==0 and q0.degrees()==(0,0,0)
J=L.resultant(NN,'t')
[J0]=[q for q,m in J.factor()[1]if q.degrees()==(68,0,0) and m==1]
assert J.degrees()==(100,0,0)
q0,v0=divmod(J,J0*S**15*(S-2)**7*(2*S-5)**5*(3*S-8)**5);assert v0==0 and q0.degrees()==(0,0,0)


# Every real exceptional scale tested at its true early degree / original driver.
def cs(P,n,d=1):return P.compose(C.constant(n)/d,t,r)
def exact_receiver(n,d,goods,old):
 l,q,m,bb=[cs(v,n,d)for v in (L,Q,M,B)]
 oldprod=one
 for u,v in old:oldprod*=v*r-u
 for u,v in goods:oldprod*=v*r-u
 assert divmod(q,oldprod)[1]==0
 for u,v in goods:
  assert bb.compose(S,t,C.constant(u)/v)!=0
  assert l.gcd(m.compose(S,t,C.constant(u)/v)).degrees()==(0,0,0)
exact_receiver(3,1,[(18,7)],[(4,1)])
assert cs(L,3).gcd(D(4*t)-2*D(2*t)).degrees()==(0,0,0) # true singular W9/W5=2
exact_receiver(5,3,[(110,57)],[(0,1)])
exact_receiver(5,2,[(10,1)],[(5,2)])
exact_receiver(8,3,[(9,2)],[(8,3)])
assert cs(L,4).degrees()==(0,4,0) and cs(Q,4).gcd(cs(B,4)).degrees()==(0,0,0)
assert cs(L,4).gcd(cs(N,4)).degrees()==(0,0,0)
xx=sp.Symbol('xx')
Jr=sp.Poly.from_dict({(i,):sp.Rational(int(v.numerator),int(v.denominator))
                      for (i,j,k),v in J0.to_dict().items()},xx,domain=sp.QQ)
assert Jr.count_roots()==22
print('Paired clean9 has a guarded degree-68 scale projection, with 22 real scales; all exceptional scales excluded.',flush=True)
degrees={}
for p in (1609,):
 U=fmpz_mod_poly_ctx(p)
 def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,p)%p
 def jred(f):return U([cv(f.to_dict().get((i,0,0),fmpq(0))) for i in range(f.degrees()[0]+1)])
 j=jred(J0);Sbad=cbs=[];jhold=j.degree()==68 and j.gcd(j.derivative()).degree()==0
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
  ll,nn=sp(L,1),sp(NN,1)
  gt=ll.gcd(nn)
  assert ll.degree()==5 and gt.degree()==1 and m==1
  t0=-gt[0]/gt[1]
  Qq,Mm=sp(Q,2,t0),sp(M,2,t0)
  g=Qq.gcd(Mm)
  assert Qq.degree()==2 and g.degree()==1
  r0=-g[0]/g[1]

  dd=D(2*t)
  D2=sp(dd,1)(t0);D3=sp(D(S*t),1)(t0);D8=sp(D(r*t),2,t0)(r0)
  assert all(v!=0 for v in (t0,D2,D3,D8)) and a not in (0,1,2,3,4) and r0 not in (0,1,2,a)
  assert sp(B,2,t0)(r0)!=0 and sp((S-4)*r*r+6*r-2*S,2,t0)(r0)!=0
  x=Z.gen()
  frac=lambda n,m:F(n)/m
  Fd=lambda yy: 132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1
  vfit=lambda yy:yy*((a-4)*yy*yy+6*yy-2*a)/(2-a)
  pfit=lambda yy:((a-4)*yy*yy+6*yy-2*a)/(2-a)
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
  h8=vfit(r0);w8=Wb(r0,h8)
  u8=(r0-1)*h8-dot(uu,bb(r0,h8))
  u9=-dot(uu,bb(r0,F(0)))
  FF=[coeff(q)for q in [[z**5 for z in oldX],[z*z*v for z,v in zip(oldX,oldV)],oldW]]
  sc=lambda j,yy:yy**6/6 if j==0 else yy*0
  LL=[]
  for j,cg in enumerate(FF):
   l2=(dot(cg,gg(F(2),F(0)))-sc(j,F(2)))/oldW[2]
   lS=(dot(cg,gg(a,F(0)))-sc(j,a))/oldW[4]
   LL.append((l2*(a-x)+lS*(x-2))/(a-2))
  test8=[r0**5,r0*r0*h8,w8]
  E8=[test8[j]-dot(FF[j],bb(r0,h8))-LL[j](r0)*u8 for j in range(3)]
  D9=[dot(FF[j],gg(r0,F(0)))-sc(j,r0)-LL[j](r0)*Wb(r0,F(0))for j in range(3)]
  assert E8[0]!=0
  tau=-D9[0]/E8[0]
  assert tau!=0 and all(v+tau*w==0 for v,w in zip(D9,E8))
  W9=Wb(r0,F(0))+tau*u8
  k0=-frac(3,4)*D2
  assert k0*W9==D8
  zs=[F(1),F(2),a,r0];vs=[F(1),F(-4),a*a*(2-a),h8]
  ws=[F(0),F(0),oldW[3],w8]
  from math import prod
  from itertools import combinations
  def lag(vals):
   return sum((v*prod((x-b)/(c-b)for b in zs if b!=c)for c,v in zip(zs,vals)),Z(0))
  Pm=lag([(Fd(t0*vv)-k0*w)/pfit(vv)for vv,w in zip(zs,ws)])
  PP=[]
  for j,cg in enumerate(FF):
   PP.append(lag([(dot(cg,gg(z,v))-sc(j,z)-LL[j](z)*w)/v for z,v,w in zip(zs,vs,ws)]))
  extra=[]
  for za,va,wa,du in [(r0,h8,w8,u8),(r0,F(0),W9,u9)]:
   frow=[za**5,za*za*va,wa]
   extra.append([frow[j]-dot(FF[j],bb(za,va))-LL[j]*du for j in range(3)]+[Z(k0*du)])
  for raw in (False,True):
   Vx=vfit(x)if raw else Z(0)
   p0=pfit(x)if raw else Z(0)
   wb=Wb(x,Vx)
   base0=[dot(FF[j],gg(x,Vx))-sc(j,x)-LL[j]*wb-Vx*PP[j]for j in range(3)]
   base0.append(k0*wb+p0*Pm-Fd(t0*x))
   cut=prod(x-z for z in (zs if raw else [F(2),a,r0]))
   # Independent original row system: eliminate the five earlier taps only.
   zs7=oldX+[r0,r0];vs7=oldV+[h8,F(0)];ws7=oldW+[w8,W9]
   rows=[list(q)+[rhs]for q,rhs in zip(zip(*(bb(s,v)for s,v in zip(zs7,vs7))),gg(x,Vx))]
   u7=[(s-1)*v for s,v in zip(zs7,vs7)]
   feats=[[s**5 for s in zs7],[s*s*v for s,v in zip(zs7,vs7)],ws7]
   for j in range(3):rows.append([fval-LL[j]*uval for fval,uval in zip(feats[j],u7)]+[sc(j,x)+Vx*PP[j]])
   rows.append([k0*uval for uval in u7]+[Fd(t0*x)-p0*Pm])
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
   assert [u.degree()for u in Ds]==([3,2,2,2]if raw else[4,3,3,3]) and gh.degree()==0
   degrees[raw]=degrees.get(raw,0)+f.degree()
assert degrees=={False:68,True:68}
print('All 68 scale residues: actual original tenth-row matrices agree and both statuses have constant gcd.',flush=True)
