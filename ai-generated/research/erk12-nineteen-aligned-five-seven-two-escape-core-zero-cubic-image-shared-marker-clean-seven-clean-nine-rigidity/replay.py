import sympy as sp

def identities():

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
 Gamma=(-9*S**3*x+18*S**3+6*S*S*x*x+21*S*S*x-66*S*S-18*S*x*x+8*S*x+60*S+8*x*x-20*x)
 det=sp.factor(sp.Matrix.hstack(sp.Matrix(DD),sp.Matrix(FA),sp.Matrix(FB)).det())
 goal=-5*r*(r-1)*(r-2)**2*(r-S)**2*(x-r)*Gamma/(12*(3*S*S-15*S+20))
 assert sp.cancel(det-goal)==0

 T=3*S*S-15*S+20
 # These are exact quotients for the same original columns.
 assert FB[0]==0
 DD0=[sp.cancel(f*x*x*(x-S)*(x-2))for f in DD]
 assert sp.cancel(DD0[0]-x*x*(x-S)*(x-2)*Gamma/(12*T))==0
 assert sp.factor(sp.resultant(sp.numer(DD[0]),sp.numer(DD[1]),x)+16*S*(S-2)**2*T**3)==0
 rstar=(5*(S-2)**2*x-S*(S-2)*(3*S-5))/T
 assert sp.cancel(FA[0]+r*(r-1)*(r-2)*(r-S)*(rstar-r))==0
 J=r*(r-1)*(r-2)**2*(r-S)**2
 Q=sp.cancel((FA[1]*FB[2]-FA[2]*FB[1])/J)
 assert sp.cancel(Q.subs(r,rstar)-5*(rstar-x))==0
 A1=sp.factor(-DD0[1]*FB[2]+DD0[2]*FB[1])
 assert sp.cancel(A1-Gamma*x*x*(r-S)*(x-S)*(r-2)*(x-2)/(2*T))==0
 B=-3*S*S+2*S*r+11*S-5*r-10
 for i,j in ((0,1),(0,2),(1,2)):
  k=6 if (i,j)==(1,2)else -1
  assert sp.cancel((FA[i]*FB[j]-FA[j]*FB[i]).subs(x,r)-k*S*J*B/T)==0
 qs=(3*S-5)*(S-2)/(2*S-5)
 assert sp.cancel(Gamma.subs(x,qs)+(S-3)*(S-2)*(3*S-5)*(9*S*S-46*S+60)/(2*S-5)**2)==0
 wdev=sp.cancel((r-1)*v-(wc*base(r,v))[0])
 assert wdev.subs(r,0)==0
 fork={S:3,r:4,x:4}
 assert [f.subs(fork)for f in DD0]==[0,-32,-32]
 assert [f.subs(fork)for f in FA]==[0,112,112]
 assert [f.subs(fork)for f in FB]==[0,2,2]
 assert wdev.subs(fork)==-120 and w(x,0).subs(fork)==sp.Rational(112,3)
 print('original clean-nine determinant, unpaired rank and unique real paired exception: exact')

identities()

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_mat
from itertools import combinations
from collections import Counter
from math import prod
p=1697
Fp=fmpz_mod_poly_ctx(p);D5=Fp([-1,20,-120,300,-330,132]); Y=Fp.gen()
etas=sorted(int(x)for x,m in D5.roots()if m==1);assert etas==[216,337,849,1361,1482]
iv=lambda a:pow(int(a)%p,-1,p)
stats=Counter();bad=[]
for eta in etas:
 P0,rem=divmod(D5,Y-eta);assert rem==0
 Pt=lambda y:sum(int(c)*y**j for j,c in enumerate(P0.coeffs()))
 H=4*Pt(3*Y)-9*Pt(2*Y)
 assert H.degree()==4
 for factor,mul in H.factor()[1]:
  K=fq_default_ctx(modulus=factor,var='j');F=fq_default_poly_ctx(K);x=F.gen();t=K.gen()
  P=lambda z:sum((K(int(v))*z**i for i,v in enumerate(P0.coeffs())),K(0))
  FF=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
  if t==0 or P(2*t)==0 or mul!=1:
   bad.append((eta,'fixed guard',factor.degree(),str(t)));continue
  theta=K(eta)/t; mu=-K(3)*iv(2)*t*t*P(2*t)
  Wm=lambda z:-K(2)*iv(3)*z*P(t*z)/P(2*t)
  W9=Wm(K(4))
  tau=(K(112)*iv(3)-W9)*iv(120)
  if tau==0:
   bad.append((eta,'tau guard',factor.degree()));continue
  V8=16/tau-56
  if V8==0 or K(4)==theta:
   bad.append((eta,'V8 or host',factor.degree()));continue
  def dot(a,b):return sum((x*y for x,y in zip(a,b)),K(0))
  X=[1,2,2,3,3]; V=[1,-4,0,-9,0]
  W=[K(0),K(0),K(-4)*iv(3),K(12),K(-9)*iv(2)]
  # W clean7 at S=3 is -3^3*(27-45+20)/12=-9/2.
  bb=lambda z,v:[z,z*z,z**3,v,z**4+(z-1)*v*iv(5)]
  gg=lambda z,v:[(z*z-v)*iv(2),(z**3-v)*iv(3),(z**4+(z-2)*v)*iv(4),(1-z)*v,(z**5+v*(z*z+z-3))*iv(5)]
  M=nmod_mat([[bb(z,v)[i]for z,v in zip(X,V)]for i in range(5)],p)
  assert M.det()!=0
  Mi=M.inv()
  coeff=lambda f:[sum((f[i]*int(Mi[i,j])for i in range(5)),K(0))for j in range(5)]
  uc=coeff([(z-1)*K(v)for z,v in zip(X,V)])
  W8=dot(uc,gg(K(4),V8))
  assert W9==dot(uc,gg(K(4),K(0)))+tau*(-dot(uc,bb(K(4),V8))+3*V8)
  fs=[coeff(list(map(K,[z**5 for z in X]))),coeff(list(map(K,[z*z*v for z,v in zip(X,V)]))),coeff(W)]
  sc=lambda j,z:z**6*iv(6)if j==0 else 0
  zs=list(map(K,[1,2,3,4])); vs=[K(1),K(-4),K(-9),V8]
  ws=[K(0),K(0),K(12),W8]
  fits=[];Ls=[]
  def lag(Z,V):
   return sum((v*prod((x-y)/(z-y)for y in Z if y!=z)for z,v in zip(Z,V)),F([]))
  for i,fc in enumerate(fs):
   l2=(dot(fc,gg(K(2),K(0)))-sc(i,K(2)))/W[2]
   l3=(dot(fc,gg(K(3),K(0)))-sc(i,K(3)))/W[4]
   L=l2*(3-x)+l3*(x-2);Ls.append(L)
   fits.append(lag(zs,[(dot(fc,gg(z,v))-sc(i,z)-L(z)*w)/v for z,v,w in zip(zs,vs,ws)]))
  Va=lag(zs,vs)
  Ma=lag(zs,[(FF(t*z)-mu*(z-theta)*w)/v for z,v,w in zip(zs,vs,ws)])
  recv=[K(4),K(4)]; vr=[V8,K(0)]; wr=[W8,W9]
  slots=list(zip(recv,vr,wr))
  ucdev=[(z-1)*v-dot(uc,bb(z,v))for z,v,w in slots]
  assert ucdev[0]==-120
  for i,fc in enumerate(fs):
   f8=(K(4**5),16*V8,W8)[i]
   assert dot(fc,gg(K(4),K(0)))-sc(i,K(4))-Ls[i](4)*W9+tau*(f8-dot(fc,bb(K(4),V8)))==0
  for raw in (False,True):
   Sv=Va if raw else F([])
   dd=gg(x,Sv);Wb=dot(uc,dd)
   v0=[dot(fc,dd)-sc(i,x)-Wb*L-Sv*P0 for i,(fc,L,P0)in enumerate(zip(fs,Ls,fits))]
   v0.append(mu*(x-theta)*Wb+Sv*Ma-FF(t*x))
   cols=[]
   for (z,v,w),du in zip(slots,ucdev):
    h=[z**5,z*z*v,w]
    out=[f-dot(c,bb(z,v))-L*du for f,c,L in zip(h,fs,Ls)]
    out.append(mu*(x-theta)*du)
    cols.append(out)
   cut=prod(x-z for z in (1,2,3,4)if raw) if raw else prod(x-z for z in (0,2,3,4))
   cross=lambda a,b:[a[i]*b[j]-a[j]*b[i]for i,j in combinations(range(4),2)]
   if not raw:
    for z0 in (0,2,3,4):
     if not any(P(z0)!=0 for P in cross(*cols)):bad.append((eta,'repeat rank',factor.degree(),z0))
   def d3(i,j,k):
    D,E=cols
    return v0[i]*(D[j]*E[k]-D[k]*E[j])-v0[j]*(D[i]*E[k]-D[k]*E[i])+v0[k]*(D[i]*E[j]-D[j]*E[i])
   pol=[]
   for tr in combinations(range(4),3):
    q,r=divmod(d3(*tr),cut);assert r==0
    pol.append(q)

   # Reassemble original columns on all five old donors and the two
   # extra donors, and eliminating only the five paid equations.
   xp=[K(z)for z in X]+recv; vp=[K(v)for v in V]+vr; wp=W+wr
   inp=list(zip(*(bb(z,v)for z,v in zip(xp,vp))))
   Up=[(z-1)*v for z,v in zip(xp,vp)]
   FF1=[[z**5 for z in xp],[z*z*v for z,v in zip(xp,vp)],wp]
   mat=[[F([u])for u in row]+[g]for row,g in zip(inp,dd)]
   for i,(rr,L,Pr) in enumerate(zip(FF1,Ls,fits)):
    mat.append([g-L*u for g,u in zip(rr,Up)]+[sc(i,x)+Sv*Pr])
   mat.append([mu*(x-theta)*u for u in Up]+[FF(t*x)-Sv*Ma])
   for col in range(5):
    j=next(i for i in range(col,5)if mat[i][col]!=0)
    mat[col],mat[j]=mat[j],mat[col]
    norm=mat[col][col][0]
    for i in range(col+1,len(mat)):
     k=mat[i][col]/norm
     mat[i]=[z-k*w for z,w in zip(mat[i],mat[col])]
     assert mat[i][col]==0
   for i,row in enumerate(mat[5:]):
    assert row[5]==cols[0][i] and row[6]==cols[1][i] and row[7]==-v0[i]
   assert all(m.degree()==3 for m in pol)
   gcd=pol[0].gcd(pol[1]).gcd(pol[2]).gcd(pol[3])
   if gcd.degree()!=0:bad.append((eta,'literal10 gcd',raw,factor.degree(),gcd.degree(),str(gcd)))
   stats['raw'if raw else'clean']+=factor.degree()
assert not bad and dict(stats)=={'clean':20,'raw':20},(stats,bad)
print('20 quartic scale residues: original clean/raw tenth row matrices agree and all cubic gcds are constant')
