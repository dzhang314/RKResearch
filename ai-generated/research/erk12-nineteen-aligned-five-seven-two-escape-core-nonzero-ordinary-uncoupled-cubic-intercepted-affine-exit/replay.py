#!/usr/bin/env python3
# Intercepted affine nonzero ordinary cubic, h-v coupling zero.
from flint import fmpq_mpoly_ctx,fmpq
from itertools import permutations
from functools import lru_cache
C=fmpq_mpoly_ctx.get(('S','t','r','x'));S,t,r,x=C.gens();o=C.constant(0);one=C.constant(1)
def dv(v,w):
 q,b=divmod(v,w);assert b==0;return q
def cf(q,j,k):
 return C.from_dict({tuple(0 if i==j else v for i,v in enumerate(a)):z for a,z in q.to_dict().items()if a[j]==k})
D=lambda y:sum((a*y**k for k,a in enumerate([-1,20,-120,300,-330,132])),o)
L=lambda y:sum((a*y**k for k,a in enumerate([1,-42,420,-1680,3150,-2772,924])),o)
assert L(x).derivative('x')==42*D(x)
T=3*S*S-15*S+20
B=(2*S-5)*r-(S-2)*(3*S-5)
H=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
Q=(3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S
Q2=cf(Q,2,2)
n=-3*S*S*T*D(2*t)*(S*t-x)-24*D(S*t)*(x-2*t)
M=24*S**3*(S-2)*B*D(r*t)+r*r*H*dv(n.compose(S,t,r,r*t),t)
P=(S-4)*x*x+6*t*x-2*S*t*t
F=P*(x-2*t)*(x-S*t)*(x-r*t)
Rho=((1-x)*L(x))%D(x)
Mat=[[cf((F*x**k)%D(x),3,j)for k in range(4)]+[cf((Rho*n)%D(x),3,j)]for j in range(5)]
@lru_cache(None)
def det(ii,jj):
 if len(ii)==0:return one
 k=ii[0]
 return sum(((-1)**a*Mat[k][j]*det(ii[1:],jj[:a]+jj[a+1:])for a,j in enumerate(jj)),o)
V=det(tuple(range(5)),tuple(range(5)))
def fs(v):return [(str(w)if sum(w.degrees())<10 else (w.degrees(),len(w.to_dict())),m)for w,m in v.factor()[1]]
assert M.degrees()==(6,5,6,0) and V.degrees()==(13,26,4,0)

M0=dv(M,(r-2)*(S-2)*(r-S))
V0=dv(V,(S-2)*D(2*t)*D(S*t))
def rem(v):
 k=0
 while v.degrees()[2]>=2:
  n=v.degrees()[2];l=cf(v,2,n)
  v=Q2*v-l*r**(n-2)*Q
  k+=1
 return v,k
Mr,j=rem(M0);Vr,k=rem(V0)
cl=cf(Mr,2,0)*cf(Vr,2,1)-cf(Mr,2,1)*cf(Vr,2,0)
JM=Q.resultant(M0,'r')
assert JM.degrees()==(19,10,0,0) and cl.degrees()==(26,21,0,0)
JM0=next(q for q,m in JM.factor()[1]if q.degrees()[1]>0)
JV0=next(q for q,m in cl.factor()[1]if q.degrees()[1]>0)
assert JM0.degrees()==(11,10,0,0) and JV0.degrees()==(19,21,0,0)
assert dv(JM,JM0*S**3*(S-2)*(S-3)*(3*S-5)*(9*S*S-46*S+60)).degrees()==(0,0,0,0)
assert dv(cl,JV0*S*Q2**3).degrees()==(0,0,0,0)
assert V0.degrees()==(7,16,4,0) and M0.degrees()==(4,5,4,0)
HH=JM0.resultant(JV0,'t')

def tenth(a,t0,r0,F,Z,f,totals,ncheck):
  x=Z.gen()
  frac=lambda n,m:F(n)/m
  Fd=lambda yy: yy*(132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1)
  vfit=lambda yy:yy*((a-4)*yy*yy+6*yy-2*a)/(2-a)
  pfit=lambda yy:((a-4)*yy*yy+6*yy-2*a)/(2-a)
  DN=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
  k0=(-3*a*a*(3*a*a-15*a+20)*DN(2*t0)*(a*t0-t0*x)-24*DN(a*t0)*(t0*x-2*t0))/(2*a*a*(3*a*a-15*a+20)*(a-2))
  assert k0.degree()==1 and k0[0]!=0 and k0==ncheck
  oldX=[F(1),F(2),F(2),a,a]
  oldV=[F(1),F(-4),F(0),a*a*(2-a),F(0)]
  Tn=3*a*a-15*a+20
  oldW=[F(0),F(0),-frac(4,3),a*a*(a-1)*(3*a-7)/3,-a**3*Tn/12]
  assert k0(2)*oldW[2]==Fd(2*t0) and k0(a)*oldW[4]==Fd(a*t0)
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
  pivot=next(j for j in range(3)if E8[j]!=0)
  tau=-D9[pivot]/E8[pivot]
  assert tau!=0 and all(v+tau*w==0 for v,w in zip(D9,E8))
  W9=Wb(r0,F(0))+tau*u8
  assert k0(r0)*W9==Fd(t0*r0)
  zs=[F(1),F(2),a,r0];vs=[F(1),F(-4),a*a*(2-a),h8]
  ws=[F(0),F(0),oldW[3],w8]
  from math import prod
  from itertools import combinations
  def lag(vals):
   return sum((v*prod((x-b)/(c-b)for b in zs if b!=c)for c,v in zip(zs,vals)),Z(0))
  Pm=lag([(Fd(t0*vv)-k0(vv)*w)/vfit(vv)for vv,w in zip(zs,ws)])
  PP=[]
  for j,cg in enumerate(FF):
   PP.append(lag([(dot(cg,gg(z,v))-sc(j,z)-LL[j](z)*w)/v for z,v,w in zip(zs,vs,ws)]))
  extra=[]
  for za,va,wa,du in [(r0,h8,w8,u8),(r0,F(0),W9,u9)]:
   frow=[za**5,za*za*va,wa]
   extra.append([frow[j]-dot(FF[j],bb(za,va))-LL[j]*du for j in range(3)]+[Z(k0*du)])
  for raw in (False,True):
   Vx=vfit(x)if raw else Z(0)
   p0=Vx
   wb=Wb(x,Vx)
   base0=[dot(FF[j],gg(x,Vx))-sc(j,x)-LL[j]*wb-Vx*PP[j]for j in range(3)]
   base0.append(k0*wb+p0*Pm-Fd(t0*x))
   cut=x*prod(x-z for z in (zs if raw else [F(2),a,r0]))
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
   assert [u.degree()for u in Ds]==([2,2,2,2]if raw else [3,3,3,3]) and gh.degree()==0
   totals[raw]=totals.get(raw,0)+f.degree()


assert HH.degrees()==(416,0,0,0)
sf=[q for q,m in HH.factor()[1]if q.degrees()[0]>3]
assert sorted((q.degrees()[0],m)for q,m in HH.factor()[1]if q.degrees()[0]>3)==[(16,1),(30,2),(64,1),(168,1)]
assert dict((str(q),m)for q,m in HH.factor()[1]if q.degrees()[0]<=3)=={
  'S':75,'S - 2':9,'S - 3':5,'3*S - 5':9,'9*S^2 - 46*S + 60':5}
assert dv(Q.resultant(B,'r'),(S-3)*(S-2)*(S-1)*(3*S-5)*(9*S*S-46*S+60)).degrees()==(0,0,0,0)
assert 46**2<4*9*60
def cs(y,a,b=1):return y.compose(C.constant(a)/b,t,r,x)
def cr(y,a,b=1):return y.compose(S,t,C.constant(a)/b,x)
assert dv(cs(Q,3),(r-4)*(7*r-18)).degrees()==(0,0,0,0)
assert dv(cs(Q,5,3),r*(57*r-110)).degrees()==(0,0,0,0)
assert cr(cs(B,3),4)==0 and cr(cs(B,3),18,7)!=0 and cr(cs(B,5,3),110,57)!=0
D2,DS=D(2*t),D(S*t)
for si,sd,ri,rd in ((3,1,18,7),(5,3,110,57)):
 a=cr(cs(M0,si,sd),ri,rd)
 assert a.degrees()==(0,5,0,0)
 assert all(a.gcd(cr(cs(z,si,sd),ri,rd))==1 for z in (V0,D2,DS))
# At the sole undivided ninth singular pair W9=-8/3, not an evaluation of its B_* quotient.
sg=cr(cs(dv(6*S*S*T*(S-2)*t*r*D(r*t)+8*n.compose(S,t,r,r*t),t),3),4)
assert sg.degrees()==(0,5,0,0)
assert sg.gcd(cr(cs(V0,3),4))==1 and sg.gcd(cs(D2,3))==1 and sg.gcd(cs(DS,3))==t-C.constant(1)/6
rrq=cf(Q,2,1);u=-cf(Q,2,0)
assert Q2.gcd(rrq)==1
def subst_num(w):
 j=w.degrees()[2]
 return sum((cf(w,2,k)*u**k*rrq**(j-k)for k in range(j+1)),o)
M2=subst_num(M0)%Q2
assert all(M2.resultant(w%Q2,'t').gcd(Q2)==1 for w in (subst_num(V0),D2,DS))
HA,HB=[JM0.resultant(z,'t')for z in (D2,DS)]
assert HA.degrees()==(55,0,0,0) and HB.degrees()==(105,0,0,0)
assert sorted((q.degrees()[0],m)for q,m in HA.factor()[1])==[(11,1),(44,1)]
assert sorted((q.degrees()[0],m)for q,m in HB.factor()[1])==[(1,1),(1,25),(15,1),(64,1)]
assert HB%((S-3)*S**25)==0
print('Quiet hull determinant: exact 416 regular scale projection, early fixed projections 55 and 105, all low-degree exceptions checked.',flush=True)

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609
assert all(prime%v!=0 for v in range(2,41))
U=fmpz_mod_poly_ctx(prime)
def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def uv(q):return U([cv(q.to_dict().get((i,0,0,0),fmpq(0)))for i in range(q.degrees()[0]+1)])
counts={}
totals={}
dispatched=[(0,proj)for proj in sf]+[(1,proj)for proj,m in HA.factor()[1]]+[(2,proj)for proj,m in HB.factor()[1]if proj.degrees()[0]>1]
for tag,proj in dispatched:
 df=proj.degrees()[0]
 fp=uv(proj)
 assert fp.degree()==df and fp.gcd(fp.derivative()).degree()==0 and fp(0)!=0
 for fac,m in fp.factor()[1]:
  assert m==1
  f=fq_default_ctx(modulus=fac,var='u',check_modulus=False);z=fq_default_poly_ctx(f);s0=f.gen()
  assert s0 not in (0,1,2,3) and z([f(int(v))for v in fac.coeffs()])(s0)==0
  def at(P,axis,t0=None,r0=None):
   A=[f(0)for _ in range(P.degrees()[axis]+1)]
   for (i,j,k,l),v in P.to_dict().items():A[(i,j,k,l)[axis]]+=f(cv(v))*s0**i*(f(1)if t0 is None else t0**j)*(f(1)if r0 is None else r0**k)
   return z(A)
  a,b=at(JM0,1),at((JV0,D2,DS)[tag],1)
  gg=a.gcd(b)
  assert a.degree()==10 and b.degree()==(21 if tag==0 else 5) and gg.degree()==1
  t0=-gg[0]/gg[1];assert t0!=0
  qr,ma,va=[at(w,2,t0)for w in (Q,M0,V0)]
  assert qr.degree()==2
  gr=qr.gcd(ma)
  if tag==0:gr=gr.gcd(va)
  counts[tag,df]=counts.get((tag,df),0)+fac.degree()
  if tag==0 and df==30:
   assert gr.degree()==0
   continue
  assert gr.degree()==1
  r0=-gr[0]/gr[1]
  assert r0 not in (0,1,2,s0) and at(B,2,t0)(r0)!=0 and at((S-4)*r*r+6*r-2*S,2,t0)(r0)!=0
  d2=at(D2,1)(t0);ds=at(DS,1)(t0)
  assert (d2==0)==(tag==1) and (ds==0)==(tag==2)
  nn=at(n,3,t0,r0);assert nn.degree()==1 and nn[0]!=0
  nx=(nn[0]+nn[1]*t0*z.gen())/(2*s0*s0*(3*s0*s0-15*s0+20)*(s0-2))
  tenth(s0,t0,r0,f,z,fac,totals,nx)
assert counts=={(0,16):16,(0,64):64,(0,168):168,(0,30):30,(1,11):11,(1,44):44,(2,15):15,(2,64):64}
print('Exact 1609 lift: degree-30 block has no common r; 248 regular, 55 early5 host, and 79 early7 host slots reconstructed.',flush=True)
li=U([0,1])
ff=fq_default_ctx(modulus=li,var='u',check_modulus=False)
zz=fq_default_poly_ctx(ff)
# At S=3, t=1/6 the early7 host is 1/2; W calibration is evaluated via an actual nonzero donor pivot.
ss,tt,rr=ff(3),ff(1)/6,ff(4)
direct=[ff(0),ff(0)]
for (i,j,k,l),a in n.to_dict().items():direct[l]+=ff(cv(a))*ss**i*tt**j*rr**k
kk=(direct[0]+direct[1]*tt*zz.gen())/(2*ss*ss*(3*ss*ss-15*ss+20)*(ss-2))
tenth(ss,tt,rr,ff,zz,li,totals,kk)
assert totals=={False:383,True:383}
print('Both literal tenth systems fail at 383 regular/singular slots; actual full leaders 2/3 and constant gcds.',flush=True)
