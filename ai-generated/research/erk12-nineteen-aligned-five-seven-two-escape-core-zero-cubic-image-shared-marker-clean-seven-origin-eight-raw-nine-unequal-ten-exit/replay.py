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



xx=x; y=sp.symbols('y'); Xi=9*S**3-39*S*S+50*S-12
Pu=(9*S**4-51*S**3+98*S*S-68*S+8)*y*y+(-18*S**4+66*S**3-36*S*S-80*S+48)*y+(36*S**4-156*S**3+200*S*S-48*S)

G=lambda u:(-9*S**3+21*S*S+8*S-20)*u+(6*S*S-18*S+8)*u*u+18*S**3-66*S*S+60*S
T=3*S*S-15*S+20
kk=Pu/((S-2)*Xi*(y-S)*(y-2))
Vy=sp.cancel(y*y*(2-y)+(y-1)*(y-S)*((y-2)*kk-4/(2-S)))
assert sp.cancel(Vy-y*G(y)/Xi)==0
U=sp.symbols('U')
B0=sp.Matrix([sp.cancel(f.subs(r,0))for f in FB])
assert list(B0)==[0,2*S,2*S]
E9=sp.Matrix([sp.cancel(a.subs(r,y)+U*b.subs(r,y))for a,b in zip(FA,FB)])
N=sp.factor(sp.Matrix.hstack(sp.Matrix(DD),B0,E9).det())
assert sp.cancel(N-5*S*y*(y-S)*(x-y)*(y-2)*(y-1)*G(x)/(6*T))==0
R=(5*(S-2)**2*x-S*(S-2)*(3*S-5))/T
Q=sp.cancel((B0[1]*E9[2]-B0[2]*E9[1])/(y*(y-S)*(y-2)*(y-1)))
assert sp.cancel(Q.subs(y,R)+10*S*(R-x))==0
assert sp.cancel(E9[0]+y*(y-1)*(y-2)*(y-S)*(R-y))==0
assert sp.cancel(DD[0]-G(x)/(12*T))==0
assert sp.cancel((DD[2]-DD[1])-G(x)/(2*T))==0
assert sp.cancel(-v-(wc*base(sp.S.Zero,v))[0])==0
assert all(sp.cancel((y*G(y)/Xi).subs(y,z)-a)==0 for z,a in ((0,0),(1,1)))
assert sp.cancel(w(x,0)-x*x*(12*x**3-(15*S+45)*x*x+(60*S+40)*x-60*S)/12)==0
print('raw-nine amplitude and true unequal-clean-ten donor-rank identities: exact')

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from flint import fq_default_ctx, fq_default_poly_ctx
ST=Counter();BAD=[]
from itertools import combinations,permutations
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
  pp=fpoly(pp);assert pp.gcd(pp.derivative()).degree()==0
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
   if s0 in [0,1,2] or z0 in [0,1,2,s0] or x==0:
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

   # This run instead regards the recovered unpaired clean clock z0
   # as literal10. Literal9 is a fifth raw.
   Xi=9*s0**3-39*s0*s0+50*s0-12
   if Xi==0: BAD.append((eta,'Xi',fac.degree()));continue
   Gamma=lambda y:(-9*s0**3+21*s0*s0+8*s0-20)*y+(6*s0*s0-18*s0+8)*y*y+18*s0**3-66*s0*s0+60*s0
   VV=lambda y:y*Gamma(y)/Xi
   theta=W(eta)/x;mu=-W(3)*iv(2)*x*x*pv(2*x)
   FF=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)
   def lag(zj,vj):
    return sum((u*prod((y-z)/(a-z)for z in zj if z!=a)for a,u in zip(zj,vj)),Z([]))
   zz=[W(1),W(2),s0,W(0)]; vt=[W(1),W(-4),Va[3],W(1)];wt=[W(0),W(0),Wa[3],W8]
   Ma=lag(zz,[(FF(x*z)-mu*(z-theta)*w)/v for z,v,w in zip(zz,vt,wt)])
   mark=FF(x*y)-mu*(y-theta)*W00(y,VV(y))-VV(y)*Ma
   qq,rem=divmod(mark,y*(y-1)*(y-2)*(y-s0))
   assert rem==0
   if qq.degree()!=2: BAD.append((eta,'raw9 marker degree',fac.degree(),qq.degree()));continue
   if qq.gcd(y*(y-1)*(y-2)*(y-s0)).degree()!=0 or qq.gcd(qq.derivative()).degree()!=0:
    BAD.append((eta,'raw9 marker guards',fac.degree()));continue
   PR=W(1-eta)
   Fref=FF(1-y);F00=Fref//(y-PR);assert Fref%(y-PR)==0
   Lub=sum((Fref[i]*sum((y**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fref-W(1))//y*iv(42)
   E4=(y-1)*(y-1+2*x)*(y-1+s0*x)*(y-1+z0*x)
   A0=y*y*(y-PR)*Lub*E4%F00;A1=y*A0%F00;A2=y*y*A0%F00
   dd0=A0[3]*A1[4]-A0[4]*A1[3]
   if dd0==0:BAD.append((eta,'Cauchy rank',fac.degree()));continue
   uu=(A0[3]*A2[4]-A0[4]*A2[3])/dd0;vv=(A1[3]*A2[4]-A1[4]*A2[3])/dd0
   U11=((1-x*y)**2-uu*(1-x*y)+vv)/(x*x)

   assert qq(z0)==0
   lin=qq//(y-z0)
   assert lin.degree()==1
   y9=-lin[0]/lin[1]
   assert y9 not in [0,1,2,s0,z0]
   v9=VV(y9);w9=W00(y9,v9); assert v9!=0
   data=[(W(0),W(1),W8),(y9,v9,w9),(z0,W(0),W9)]
   col=[]
   for z1,v1,w1 in data:
    du=(z1-1)*v1-dot(U,B(z1,v1))
    col.append([(z1**5,z1*z1*v1,w1)[i]-dot(c0,B(z1,v1))-L*du for i,(c0,L) in enumerate(zip(Cs,Ls))]+[Z([du])])
   rhs=[dot(c0,g(y,W(0)))-sc(i,y)-L*W00(y,W(0))for i,(c0,L) in enumerate(zip(Cs,Ls))]
   rhs.append(W00(y,W(0))-WF(y))
   # Independently construct the actual full stage11 matrix.
   slots=list(zip(X,Va,Wa))+data
   I=list(zip(*(B(a,b)for a,b,_ in slots)))
   U0=[(a-1)*v for a,v,w in slots]
   fs0=[[a**5 for a,v,w in slots],[a*a*v for a,v,w in slots],[w for a,v,w in slots]]
   DM=[[Z([x0])for x0 in row]+[dd]for row,dd in zip(I,g(y,W(0)))]
   for j,(rr,L)in enumerate(zip(fs0,Ls)):
    DM.append([fa-L*u for fa,u in zip(rr,U0)]+[sc(j,y)])
   DM.append([Z([u])for u in U0]+[WF(y)])
   for j in range(5):
    i=next(k for k in range(j,5)if DM[k][j]!=0)
    DM[j],DM[i]=DM[i],DM[j];den=DM[j][j][0]
    for i in range(j+1,9):
     t0=DM[i][j]/den
     DM[i]=[u-t0*v for u,v in zip(DM[i],DM[j])]
     assert DM[i][j]==0
   for j,row in enumerate(DM[5:]):
    assert row[5:]==[c[j]for c in col]+[-rhs[j]]
   Det=Z([])
   for inds in permutations(range(4)):
    sg=(-1)**sum(a>b for i,a in enumerate(inds)for b in inds[i+1:])
    Det+=sg*prod(c[j]for c,j in zip((rhs,*col),inds))
   assert U11.degree()==2 and U11.gcd(Det).degree()==0
   ST['unpaired on clean11']+=fac.degree()
assert not BAD and dict(ST)=={('S',3,8,1):200,('z',2,2,1):200,('ex',2,7,0):20,'unpaired on clean11':200},(BAD,ST)
print('20 projection exceptions and 200 true linear raw-nine and original clean-eleven matrices: unequal pair excluded')
