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
FA=[];FB=[];DD=[];UV=[]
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
 zs=[0,1,2,S]; vs=[1,1,-4,S*S*(2-S)]; ws=[w(0,1),0,0,W[3]]
 vals=[sp.cancel((adv(a,b)-model.subs(x,a)-L.subs(x,a)*wc0)/b)for a,b,wc0 in zip(zs,vs,ws)]
 PH=sum(val*sp.prod((x-z0)/(z-z0)for z0 in zs if z0!=z)for z,val in zip(zs,vals))
 UV.append(sp.cancel(adv(x,1)-adv(x,0)-(w(x,1)-w(x,0))*L-PH))

G=-9*S**3*x+18*S**3+6*S**2*x*x+21*S*S*x-66*S*S-18*S*x*x+8*S*x+60*S+8*x*x-20*x
cols=[sp.Matrix([q.subs(r,0)for q in FB]),sp.Matrix([q.subs(r,x)for q in FA]),sp.Matrix(UV),sp.Matrix([sp.diff(x*x*(x-S)*(x-2)*d,x)for d in DD])]
from itertools import combinations
for zz in combinations(range(4),3):
 ds=sp.factor(sp.Matrix.hstack(*(cols[i]for i in zz)).det())
 rem=sp.rem(sp.numer(ds),G,x)
 assert rem==0

print('clean-nine first-three derivative rank modulo Gamma: exact')
tt,ss,z0=sp.symbols('tt ss z0')
Q=lambda u:sum(c*u**i for i,c in enumerate(sp.symbols('p0:5')))
TT=lambda u:3*u*u-15*u+20
KK=sp.cancel((8*Q(tt*ss)-ss*ss*TT(ss)*Q(2*tt))/(ss-2))
H0=12*z0**3-(15*ss+45)*z0*z0+(60*ss+40)*z0-60*ss
R0=sp.cancel((8*Q(tt*z0)+z0*H0*Q(2*tt))/(z0-2))
assert sp.denom(KK)==1 and sp.denom(R0)==1 and sp.cancel(R0.subs(z0,ss)-KK)==0
R1=sp.cancel((R0-KK)/(z0-ss))
assert sp.denom(R1)==1 and sp.Poly(R1,ss,z0).total_degree()<=2
print('exact two clean marker divisions and total degree-two first projection input')

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from flint import fq_default_ctx, fq_default_poly_ctx
ST=Counter();BAD=[]
from itertools import combinations, permutations
from math import prod
p=1697
Fp=fmpz_mod_poly_ctx(p);g5=Fp([-1,20,-120,300,-330,132]);labs=sorted(int(x)for x,m in g5.roots()if m==1)
assert labs==[216,337,849,1361,1482]
C=fmpz_mod_mpoly_ctx.get(('t','S','z'),modulus=p)
t,S,z=C.gens()
def div(f,g):
 a,b=divmod(f,g);assert b==0,(f,g,b);return a
for eta in labs:
 P0,_=divmod(g5,Fp([-eta,1]));pc=list(map(int,P0.coeffs()))
 P=lambda x:sum((c*x**i for i,c in enumerate(pc)),C.constant(0))
 T=lambda X:3*X**2-15*X+20
 G=(-9*S**3+21*S*S+8*S-20)*z+(6*S*S-18*S+8)*z*z+18*S**3-66*S*S+60*S
 H=12*z**3-(15*S+45)*z*z+(60*S+40)*z-60*S
 K=div(8*P(t*S)-S*S*T(S)*P(2*t),S-2)
 RR=div(div(8*P(t*z)+z*H*P(2*t),z-2)-K,z-S)
 RS=G.resultant(RR,'z')
 RT=K.resultant(RS,'S')

 lk=sum((int(c)*t**i for (i,j,l),c in K.to_dict().items()if j==3),C.constant(0))
 assert RT.degrees()[0]==52 and lk.degrees()[0]==4
 pr=div(RT,lk**3)
 assert pr.degrees()[0]==40
 fpoly=lambda q:Fp([int(q.to_dict().get((j,0,0),0))for j in range(q.degrees()[0]+1)])
 for pp,ex in ((lk,True),(pr,False)):
  pp=fpoly(pp);assert pp.degree()==(4 if ex else 40) and pp.gcd(pp.derivative()).degree()==0
  for fac,mm in pp.factor()[1]:
   W=fq_default_ctx(modulus=fac,var='j');Z=fq_default_poly_ctx(W);x=W.gen()
   ev=lambda f:Z([sum((W(int(v))*x**i for (i,j0,k),v in f.to_dict().items()if j0==j),W(0))for j in range(f.degrees()[1]+1)])
   k=ev(K);rs=ev(RS)
   gcd=k.gcd(rs)
   if ex:
    ST['ex',k.degree(),rs.degree(),gcd.degree()]+=fac.degree();continue
   ST['S',k.degree(),rs.degree(),gcd.degree()]+=fac.degree()
   if gcd.degree()!=1:BAD.append((eta,'S gcd',fac.degree()));continue
   s0=-gcd[0]/gcd[1]
   evZ=lambda f:Z([sum((W(int(v))*x**i*s0**j for (i,j,k0),v in f.to_dict().items()if k0==k),W(0))for k in range(f.degrees()[2]+1)])
   gz=evZ(G); rz=evZ(RR); gg=gz.gcd(rz)
   ST['z',gz.degree(),rz.degree(),gg.degree()]+=fac.degree()
   if gg.degree()!=1:BAD.append((eta,'z gcd',fac.degree()));continue
   z0=-gg[0]/gg[1]
   if s0 in [0,1,2] or z0 in [0,2,s0] or x==0:
    BAD.append((eta,'label guard',fac.degree(),str(s0),str(z0),str(x)));continue

   # Literal10 clean equations; divide the raw-origin added column
   # by the true nonzero V8 before taking any residues.
   y=Z.gen()
   pv=lambda y:sum((W(int(c))*y**j for j,c in enumerate(pc)),W(0))
   if pv(2*x)==0:BAD.append((eta,'clean marker scale',fac.degree()));continue
   iv=lambda v:pow(int(v)%p,-1,p)
   X=list(map(W,[1,2,2]))+[s0,s0]
   Va=[W(1),W(-4),W(0),s0*s0*(2-s0),W(0)]
   Wa=[W(0),W(0),W(-4)*iv(3),s0*s0*(s0-1)*(3*s0-7)*iv(3),-s0**3*T(s0)*iv(12)]
   B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
   g=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
   dot=lambda a,b:sum((x*y for x,y in zip(a,b)),W(0))
   M=[list(r0)for r0 in zip(*(B(u,v)for u,v in zip(X,Va)))]
   M0=[v+[W(int(i==j))for j in range(5)]for i,v in enumerate(M)]
   for i in range(5):
    k=next(j for j in range(i,5)if M0[j][i]!=0)
    M0[i],M0[k]=M0[k],M0[i]
    d=M0[i][i];M0[i]=[a/d for a in M0[i]]
    for j in range(5):
     if i!=j:M0[j]=[a-M0[j][i]*b for a,b in zip(M0[j],M0[i])]
   MI=[v[5:]for v in M0]
   fit=lambda q0:[sum((q0[i]*MI[i][j]for i in range(5)),W(0))for j in range(5)]
   U=fit([(u-1)*v for u,v in zip(X,Va)]); W00=lambda z,v:dot(U,g(z,v))
   Ls=[]; Cs=[fit([u**5 for u in X]),fit([u*u*v for u,v in zip(X,Va)]),fit(Wa)]
   sc=lambda i,x:x**6*iv(6)if i==0 else 0
   for i,cc in enumerate(Cs):
    l2=(dot(cc,g(W(2),W(0)))-sc(i,W(2)))/Wa[2]
    ls=(dot(cc,g(s0,W(0)))-sc(i,s0))/Wa[4]
    Ls.append(((s0-y)*l2+(y-2)*ls)/(s0-2))
   # Although V8 is not known, the true normalized extra column at
   # the numerical origin is homogeneous linear in V8.
   X8=W(0);V8=W(1);W8=W00(X8,V8)
   W9=W00(z0,W(0));WF=lambda v:-W(2)*iv(3)*v*pv(x*v)/pv(2*x)
   assert WF(z0)==W9
   data=[(X8,V8,W8),(z0,W(0),W9)]
   DU=[(r-1)*v-dot(U,B(r,v))for r,v,w in data];assert DU[0]==0
   cols=[[(r**5,r*r*v,w)[i]-dot(cc,B(r,v))-L*d for i,(cc,L)in enumerate(zip(Cs,Ls))]+[Z([d])]for (r,v,w),d in zip(data,DU)]
   rhs=[dot(cc,g(y,W(0)))-sc(i,y)-L*W00(y,W(0))for i,(cc,L)in enumerate(zip(Cs,Ls))]+[W00(y,W(0))-WF(y)]
   cut=y*(y-2)*(y-s0)*(y-z0)
   D,E=cols
   pol=[]
   for i,j,k in combinations(range(4),3):
    a=rhs[i]*(D[j]*E[k]-D[k]*E[j])-rhs[j]*(D[i]*E[k]-D[k]*E[i])+rhs[k]*(D[i]*E[j]-D[j]*E[i])
    f,rrr=divmod(a,cut);assert rrr==0
    pol.append(f)
   hh=pol[0].gcd(pol[1]).gcd(pol[2]).gcd(pol[3])
   ST['clean10',max(f.degree()for f in pol),hh.degree()]+=fac.degree()
   if hh.degree()!=0:BAD.append((eta,'clean ten',fac.degree(),hh.degree(),str(hh)))

   # Raw10: V10 is an independent unknown until its original row is read.
   theta=W(eta)/x; mu=-W(3)*iv(2)*x*x*pv(2*x)
   FF=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)
   zs=list(map(W,[1,2]))+[s0,W(0)];vs=[W(1),W(-4),Va[3],V8];ws=[W(0),W(0),Wa[3],W8]
   lag=lambda vals:sum((v*prod((y-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vals)),Z([]))
   Ps=[lag([(dot(c0,g(z,v))-sc(i,z)-L(z)*w)/v for z,v,w in zip(zs,vs,ws)])for i,(c0,L) in enumerate(zip(Cs,Ls))]
   Ma=lag([(FF(x*a)-mu*(a-theta)*w)/v for a,v,w in zip(zs,vs,ws)])
   # In the marker equation the left side is not divided by y-theta.
   D0=[dot(c0,g(y,W(0)))-sc(i,y)-L*W00(y,W(0))for i,(c0,L)in enumerate(zip(Cs,Ls))]+[mu*(y-theta)*W00(y,W(0))-FF(x*y)]
   XV=[dot(c0,g(y,W(1)))-sc(i,y)-L*W00(y,W(1))-P0-D0[i]for i,(c0,L,P0)in enumerate(zip(Cs,Ls,Ps))]+[mu*(y-theta)*(W00(y,W(1))-W00(y,W(0)))+Ma]
   Dr=D[:3]+[mu*(y-theta)*DU[0]]; Er=E[:3]+[mu*(y-theta)*DU[1]]
   Det=Z([])
   for inds in permutations(range(4)):
    sign=(-1)**sum(a>b for i,a in enumerate(inds)for b in inds[i+1:])
    Det+=sign*prod(c[j]for c,j in zip((D0,XV,Dr,Er),inds))
   cut2=y*(y-1)*(y-2)*(y-s0)*(y-z0)
   q0,m0=divmod(Det,cut2)
   ST['raw10 det',Det.degree(),q0.degree(),m0==0]+=fac.degree()
   if m0!=0:BAD.append((eta,'raw determinant missing old factors',fac.degree(),str(m0)));continue

   # Exact old factors: raw labels 0,2,S are both-status, x9
   # is double from its first-three higher-rank derivative identity.

   def original(sv,slots,marker=None):
    # Independent direct paid/grade-six/marker augmented system.
    arr=list(zip(X,Va,Wa))+slots
    paid=list(zip(*(B(a,b)for a,b,_ in arr)))
    inp=[(a-1)*v for a,v,_ in arr]
    rf=[[a**5 for a,v,w in arr],[a*a*v for a,v,w in arr],[w for a,v,w in arr]]
    m=[[Z([v])for v in row]+[rhs]for row,rhs in zip(paid,g(y,sv))]
    for i,row in enumerate(rf):
     l=Ls[i]
     value=sc(i,y)+(sv*Ps[i] if marker is not None else 0)
     m.append([a-l*b for a,b in zip(row,inp)]+[value])
    if marker is None:m.append([Z([v])for v in inp]+[WF(y)])
    else:m.append([mu*(y-theta)*v for v in inp]+[FF(x*y)-sv*Ma])
    for col in range(5):
     i=next(i for i in range(col,5)if m[i][col]!=0)
     m[col],m[i]=m[i],m[col]; piv=m[col][col][0]
     for i in range(col+1,len(m)):
      f0=m[i][col]/piv
      m[i]=[a-f0*b for a,b in zip(m[i],m[col])]
      assert m[i][col]==0
    return [row[5:]for row in m[5:]]
   for i,row in enumerate(original(W(0),data)):
    assert row==[D[i],E[i],-rhs[i]]
   for sv in (W(0),W(1)):
    for i,row in enumerate(original(sv,data,True)):
     assert row==[Dr[i],Er[i],-D0[i]-sv*XV[i]]

   cutf=y*y*(y-1)*(y-2)**2*(y-s0)**2*(y-z0)**2
   line,rem=divmod(Det,cutf);assert rem==0 and line.degree()==1
   w0=-line[0]/line[1]
   if w0 in [0,1,2,s0,z0]:
    BAD.append((eta,'raw linear old root',fac.degree()));continue
   def gauss(A,lim):
    m=[list(v)for v in A]; rr=0
    for j in range(lim):
     k=next((i for i in range(rr,len(m))if m[i][j]!=0),None)
     if k is None:continue
     m[rr],m[k]=m[k],m[rr];d0=m[rr][j]
     m[rr]=[u/d0 for u in m[rr]]
     for i in range(len(m)):
      if i!=rr and m[i][j]!=0:
       d0=m[i][j];m[i]=[u-d0*v for u,v in zip(m[i],m[rr])]
     rr+=1
    return m,rr
   stage=lambda u:[[a(u),b(u),c(u),-d(u)]for a,b,c,d in zip(XV,Dr,Er,D0)]
   p0,nr=gauss(stage(z0),3)
   assert nr==3 and p0[0][-1]==0
   p0,nr=gauss(stage(w0),3)
   if nr!=3 or any(any(o!=0 for o in row)for row in p0[3:]):
    BAD.append((eta,'raw10 rank or residual',fac.degree(),nr));continue
   v10,ta8,ta9=[row[-1]for row in p0[:3]]
   wc10=W00(w0,v10)+ta9*DU[1]
   J=lag([W(0),W(0),W(0),W(1)])
   v8a=(v10-lag(vs[:-1]+[W(0)])(w0))/J(w0)
   if v8a==0 or v10==0:
    BAD.append((eta,'raw amplitude residue',fac.degree(),int(v8a==0),int(v10==0)));continue
   # First twelve clean clock hull via the residue Cauchy system.
   PR=W(1-eta)
   Fref=FF(1-y);F00=Fref//(y-PR);assert Fref%(y-PR)==0
   Lub=sum((Fref[i]*sum((y**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fref-W(1))//y*iv(42)
   E4=(y-1)*(y-1+2*x)*(y-1+s0*x)*(y-1+z0*x)
   A0=y*y*(y-PR)*Lub*E4%F00;A1=y*A0%F00;A2=y*y*A0%F00
   dd0=A0[3]*A1[4]-A0[4]*A1[3]
   if dd0==0:BAD.append((eta,'Cauchy rank',fac.degree()));continue
   uu=(A0[3]*A2[4]-A0[4]*A2[3])/dd0; vv=(A1[3]*A2[4]-A1[4]*A2[3])/dd0
   U11=((1-x*y)**2-uu*(1-x*y)+vv)/(x*x)
   # Four actual equations in three additional taps, from original
   # grade-six and the stipulated clean W driver.
   u10=(w0-1)*v10-dot(U,B(w0,v10))
   f10=[w0**5,w0*w0*v10,wc10]
   New=[val-dot(c0,B(w0,v10))-L*u10 for val,c0,L in zip(f10,Cs,Ls)]+[Z([u10])]
   D1,E1=cols
   for i,row in enumerate(original(W(0),data+[(w0,v10,wc10)])):
    assert row==[D1[i],E1[i],New[i],-rhs[i]]
   Det11=Z([])
   for inds in permutations(range(4)):
    sig=(-1)**sum(a>b for i,a in enumerate(inds)for b in inds[i+1:])
    Det11+=sig*prod(c[j]for c,j in zip((rhs,D1,E1,New),inds))
   if U11.gcd(Det11).degree()!=0:BAD.append((eta,'clean11 survivor',fac.degree(),U11.gcd(Det11).degree()))
   ST['raw10 clean11']+=fac.degree()




assert not BAD and dict(ST)=={('S',3,8,1):200,('z',2,2,1):200,('clean10',3,0):200,('raw10 det',10,5,True):200,'raw10 clean11':200,('ex',2,7,0):20},(ST,BAD)
print('20 leading-coefficient exceptions and 200 exact ordinary inlet residues checked')
print('200 original clean/raw tenth and clean eleventh matrices: origin-eighth chart excluded')