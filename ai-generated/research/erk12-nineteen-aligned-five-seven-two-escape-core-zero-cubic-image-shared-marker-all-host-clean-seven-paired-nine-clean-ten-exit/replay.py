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

Delta=red(U*tau)
E9=a8+sp.Matrix([0,0,Delta])
Bt=b8-sp.Matrix([0,0,Delta/V8])
assert Bt[0]==0
assert red(Bt[1]-(r-S)*(r-2))==0
assert all(x not in c.free_symbols for c in Bt)
P=[(D[0],E9[0]),
   (red(D[2]*Bt[1]-D[1]*Bt[2]),red(E9[2]*Bt[1]-E9[1]*Bt[2]))]
vals=[]
guards=[]
for d,e in P:
 a=red(d*U-w(x,0)*e); b=red(-2*x*e/3)
 na,da=sp.fraction(a);nb,db=sp.fraction(b)
 cf=sp.lcm(da,db)
 aa,bb=sp.cancel(cf*a),sp.cancel(cf*b)
 cc=sp.gcd(aa,bb)
 aa,bb=sp.cancel(aa/cc),sp.cancel(bb/cc)
 assert red(aa*b-bb*a)==0
 dump=lambda z:[(ij,int(c))for ij,c in sp.Poly(z,x,r,S).terms()]
 # only a common factor; exact scope excludes its nonconstant zeros if divided.
 vals.append((dump(aa),dump(bb),str(sp.factor(cc/cf))))
 guards.append(cc/cf)

g0=r*x*(r-S)*(r-2)*(r-1)/(12*(3*S*S-15*S+20))
H_v=sp.cancel(-sp.fraction(V8)[0]/r**2)
g1=r*x*(r-S)**2*(r-2)**2*(r-1)/(48*S*(3*S*S-15*S+20)*(-3*S*S+2*S*r+11*S-5*r-10)*H_v)
assert red(guards[0]-g0)==0
assert red(guards[1]-g1)==0
print('original paired rows and normalized clean-tenth quadratics: exact')



T0=3*S*S-15*S+20
for aa,bb,_ in vals:
 mk=lambda a:sp.Poly.from_dict(dict(a),(x,r,S)).as_expr()
 assert sp.rem(mk(aa),T0,S)==0
 assert sp.rem(mk(bb).subs(x,2),T0,S)==0
alfa=sp.symbols("alfa")
assert sp.Poly(alfa**4-990*alfa**2+179685,alfa).is_irreducible
print('shared leading T=0 witness identities and common quartic field: exact')


from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx,fmpq_poly,fmpz_poly,fmpq
from math import lcm,gcd
C=fmpq_mpoly_ctx.get(('h','z','r','S','t','eta'))
h,z,r,S,t,al=C.gens(); e=(al+33)/66; nil=C.constant(0)
E4=al**4-990*al**2+179685
assert (66*e**4-132*e**3+84*e*e-18*e+1)%E4==0
red=lambda a:a%E4
iv=lambda n:fmpq(1,n)
co=[-1,20,-120,300,-330,132]
P=lambda X:red(sum((a*sum((X**(i-1-j)*e**j for j in range(i)),nil) for i,a in enumerate(co) if i),nil))
F=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
T=lambda X:3*X*X-15*X+20
B=lambda X:-3*S*S+2*S*X+11*S-5*X-10
def div(a,b):
 q,r0=divmod(a,b)
 assert red(r0)==0
 return red(q)
P2=P(2*t)
K=div(8*P(t*S)-S*S*T(S)*P2,S-2)
Z0=r*(r-2)*(2*r-5)-S*T(r)
R1=div(div(8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P2,r-2)-S*B(S)*K,r-S)
raw=vals
Q=[]
for aa,bb,_ in raw:
 v=lambda cc:C.from_dict({(0,i,j,k,0,0):q for (i,j,k),q in cc})
 Q.append(red((v(aa)*P2+v(bb)*P(t*z))//((z-2)*(z-S)*(z-r))))
Fr=F(1-h);Fr0=div(Fr,h-(1-e))
Fco=[Fr.to_dict().get((i,0,0,0,0,0),0)for i in range(7)]
L=sum((a*sum((h**(i-j-1)*iv(j+1)for j in range(i)),nil)for i,a in enumerate(Fco)if i),nil)-iv(42)*div(Fr-1,h)
Eclean=(h-1)*(h-1+2*t)*(h-1+t*S)*(h-1+t*r)
H0=red(h*h*(h-1+e)*L*Eclean%Fr0)
H1=red(h*H0%Fr0);H2=red(h*H1%Fr0)
cf=lambda f,j,k:C.from_dict({tuple(0 if b==j else c for b,c in enumerate(ij)):a for ij,a in f.to_dict().items()if ij[j]==k})
a0,b0=cf(H0,0,3),cf(H0,0,4);a1,b1=cf(H1,0,3),cf(H1,0,4);a2,b2=cf(H2,0,3),cf(H2,0,4)
H=red((a0*b1-b0*a1)*(1-t*z)**2-(a0*b2-b0*a2)*(1-t*z)+a1*b2-b1*a2)


CF=C
CZ=fmpz_mpoly_ctx.get(('h','z','r','S','t','eta'))
def zi(f):
 d=f.to_dict(); c=lcm(*(int(v.denominator)for v in d.values()))
 vals={ij:int(v*c)for ij,v in d.items()}
 gg=gcd(*vals.values())
 assert c%1697 and gg%1697
 return CZ.from_dict({ij:v//gg for ij,v in vals.items()})
P2z=zi(P2)
K,R1,Q0,Q1,H=map(zi,(K,R1,*Q,H));Q=[Q0,Q1]
C=CZ; h,z,r,S,t,al=C.gens(); E4=al**4-990*al**2+179685
red=lambda a:a%E4
def mul(*a):
 v=C.constant(1)
 for b in a:v=red(v*b)
 return v
def rpwr(a,n):
 b=C.constant(1)
 while n:
  if n&1:b=mul(a,b)
  n//=2
  if n:a=mul(a,a)
 return b
def fast32(f,g,j):
 a,b,c,d=[cf(f,j,k)for k in range(3,-1,-1)]
 u,v,w=[cf(g,j,k)for k in range(2,-1,-1)]
 assert a!=0 and u!=0
 u2,v2,w2=mul(u,u),mul(v,v),mul(w,w)
 ab,ac,ad,bd,cd=mul(a,b),mul(a,c),mul(a,d),mul(b,d),mul(c,d)
 aw,bv,cu=mul(a,w),mul(b,v),mul(c,u)
 term0=mul(mul(a,aw)-mul(a,bv)-2*mul(a,cu)+mul(b,b,u),w2)
 term1=mul(mul(ac,v2)+mul(3*ad-mul(b,c),u,v)+mul(mul(c,c)-2*bd,u2),w)
 term2=mul(bd*u-ad*v,v2)+mul(mul(d,d,u)-cd*v,u2)
 return red(term0+term1+term2)
def prem(c0,a,j,x):
 n0=c0.degrees()[j]
 b=cf(c0,j,n0)
 steps=0
 while a!=0 and a.degrees()[j]>=n0:
  m=a.degrees()[j]
  a=red(b*a-cf(a,j,m)*x**(m-n0)*c0)
  assert a==0 or a.degrees()[j]<m
  steps+=1
 assert a!=0
 return a,steps,b

def premhor(f,A,j,x):
 aa=[None]*(A.degrees()[j]+1)
 dd={}
 for ij,c in A.to_dict().items():
  i=ij[j];z=tuple(0 if h==j else k for h,k in enumerate(ij))
  dd.setdefault(i,{})[z]=c
 for i in range(len(aa)):
  aa[i]=C.from_dict(dd.get(i,{}))
 n=len(aa)-1
 assert n>=3 and f.degrees()[j]==3
 a0,a1,a2,L=[cf(f,j,i)for i in range(4)]
 R0,R1,R2=aa[n-2],aa[n-1],aa[n]
 P0=C.constant(1)
 for i in range(n-3,-1,-1):
  P0=mul(P0,L)
  R0,R1,R2=mul(P0,aa[i])-mul(a0,R2),mul(L,R0)-mul(a1,R2),mul(L,R1)-mul(a2,R2)
 return R0+x*R1+x*x*R2,n-2,L
def rtdiv(k,v): # exact t division in the common quartic field
 def tr(a,n):return C.from_dict({e:c for e,c in a.to_dict().items()if e[4]<n})
 def rev(a,n):return C.from_dict({tuple(n-k if i==4 else k for i,k in enumerate(e)):c for e,c in a.to_dict().items()})
 n=k.degrees()[4];m=v.degrees()[4];assert n>=m
 rk,rv=rev(k,n),rev(v,m)
 h0=cf(rv,4,0)
 assert h0.degrees()[5]==0
 one=C.constant(1);ini=C.constant(fmpq(1)/h0.leading_coefficient())
 mm=1;size=n-m+1
 while mm<size:
  mm=min(mm*2,size)
  ini=red(tr(ini*(2-tr(rv*ini,mm)),mm))
 q=rev(red(tr(rk*ini,size)),n-m)
 assert red(q*v-k)==0
 return q
LB=cf(R1,2,3); LL=cf(K,3,3)
Mper=fast32(K,LB,3)
ZT=fast32(K,T(S),3)
J=[]
for i,(x,y) in enumerate(((Q[0],Q[1]),(Q[0],H))):
 A=red(x.resultant(y,'z'))
 rp,s1,LB=premhor(R1,A,2,r)
 ex=rp.degrees()[2]+3*s1-A.degrees()[2]
 BB=fast32(R1,rp,2)
 sp,s2,LL=premhor(K,BB,3,S)
 ey=sp.degrees()[3]+3*s2-BB.degrees()[3]
 JJ=fast32(K,sp,3)
 mult=mul(rpwr(LL,ey),rpwr(Mper,ex))
 ZC=C
 Eold=E4
 C=CF
 E4=CF.from_dict({ij:int(a)for ij,a in E4.to_dict().items()})
 jj=rtdiv(CF.from_dict({ij:int(a)for ij,a in JJ.to_dict().items()}),CF.from_dict({ij:int(a)for ij,a in mult.to_dict().items()}))
 C=ZC; E4=Eold
 J.append(jj)

ZC=C
Eold=E4
C=CF
cq=lambda G:CF.from_dict({ij:int(a)for ij,a in G.to_dict().items()})
E4=cq(E4)
Lq,Mq,ZTq,P2q=map(cq,(LL,Mper,ZT,P2z))
G16=rtdiv(Mq,Lq)
assert [f.degrees()[4]for f in (Lq,P2q,ZTq,G16)]==[4,4,8,16]
assert [f.degrees()[4]for f in J]==[633,502]
D=mul(rpwr(Lq,28),rpwr(P2q,12),rpwr(ZTq,6),rpwr(G16,4))
assert D.degrees()[4]==272
jexact=[rtdiv(a,D)for a in J]
assert [f.degrees()[4]for f in jexact]==[361,230]
print('shared quartic field: exact norm degrees 633/502, exact common artifact divisor degree 272',flush=True)
from flint import fmpz_mod_poly_ctx
pm=1697;Zp=fmpz_mod_poly_ctx(pm)
def modat(f,e):
 out=[0]*(f.degrees()[4]+1); aa=(66*e-33)%pm
 for (q,r,s,t,i,j),k in f.to_dict().items():
  assert q==r==s==t==0
  den=int(k.denominator)%pm
  assert den!=0
  out[i]=(out[i]+(int(k.numerator)%pm)*pow(den,-1,pm)*pow(aa,j,pm))%pm
 return Zp(out)
for eh in (216,337,1361,1482):
 aa,bb=[modat(j,eh)for j in jexact]
 assert (aa.degree(),bb.degree())==(361,230)
 assert aa.gcd(bb).degree()==0
 print('good-place residual gcd constant at host',eh,flush=True)

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx

def verify_strata(p,eta):
 C=fmpz_mod_mpoly_ctx.get(('h','z','r','S','t'),modulus=p)
 h,z,r,S,t=C.gens(); one=C.constant(1); nil=C.constant(0)
 cc=lambda v:C.constant(v%p)
 iv=lambda v:pow(v%p,-1,p)
 Fp=fmpz_mod_poly_ctx(p)
 g5=Fp([-1,20,-120,300,-330,132]); pp,rem=divmod(g5,Fp([-eta,1])); assert rem==0
 P=lambda X:sum((int(a)*X**i for i,a in enumerate(pp.coeffs())),nil)
 T=lambda X:3*X*X-15*X+20
 B=lambda X:-3*S*S+2*S*X+11*S-5*X-10
 F=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
 exact=lambda f,g:divmod(f,g)[0] if divmod(f,g)[1]==0 else (_ for _ in ()).throw(AssertionError())
 K=exact(8*P(t*S)-S*S*T(S)*P(2*t),S-2)
 Z0=r*(r-2)*(2*r-5)-S*T(r)
 RR=8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P(2*t)
 R1=exact(exact(RR,r-2)-S*B(S)*K,r-S)
 raw=vals
 Q=[]
 for a,b,guard in raw:
  u=lambda v:C.from_dict({(0,i,j,k,0):q%p for (i,j,k),q in v})
  q0,rx=divmod(u(a)*P(2*t)+u(b)*P(t*z),(z-2)*(z-S)*(z-r))
  assert q0.degrees()[1]<=2
  Q.append(q0)
 Fr=F(1-h); Fr0=exact(Fr,h-(1-eta))
 Fco=[int(Fr.to_dict().get((i,0,0,0,0),0))for i in range(7)]
 L=sum((a*sum((h**(i-j-1)*iv(j+1)for j in range(i)),nil)for i,a in enumerate(Fco)if i),nil)-iv(42)*exact(Fr-1,h)
 E4=(h-1)*(h-1+2*t)*(h-1+S*t)*(h-1+r*t)
 H0=(h*h*(h-(1-eta))*L*E4)%Fr0
 H1=h*H0%Fr0;H2=h*H1%Fr0
 rd=lambda g,j:C.from_dict({(0,b,c,d,e):int(v)for (a,b,c,d,e),v in g.to_dict().items()if a==j})
 d=rd(H0,3)*rd(H1,4)-rd(H0,4)*rd(H1,3)
 u=rd(H0,3)*rd(H2,4)-rd(H0,4)*rd(H2,3)
 v=rd(H1,3)*rd(H2,4)-rd(H1,4)*rd(H2,3)
 H=d*(1-t*z)**2-u*(1-t*z)+v
 def pn(g):return Fp([int(g.to_dict().get((0,0,0,0,j),0))for j in range(g.degrees()[4]+1)])
 out=[]; As=[]; Bs=[];
 for lab,i,j in [('Q0Q1',Q[0],Q[1]),('Q0H',Q[0],H)]:
  A=i.resultant(j,'z')
  B2=R1.resultant(A,'r')
  jjpoly=K.resultant(B2,'S')
  jj=pn(jjpoly)
  out.append(jj);As.append(A);Bs.append(B2)

 from flint import fq_default_ctx,fq_default_poly_ctx
 from collections import Counter
 from math import prod
 cf=lambda f,i,k:C.from_dict({tuple(0 if a==i else b for a,b in enumerate(e)):int(v)for e,v in f.to_dict().items()if e[i]==k})
 L=cf(K,3,3); Lr=cf(R1,2,3)
 L0=pn(L); P2p=pn(P(2*t)); Tnorm=pn(K.resultant(T(S),'S'))
 H16,rem=divmod(pn(K.resultant(Lr,'S')),L0); assert rem==0
 assert [q.degree()for q in (L0,P2p,Tnorm,H16)]==[4,4,8,16]
 F=[L0,P2p,Tnorm,H16]
 assert all(a.gcd(a.derivative()).degree()==0 and all(a.gcd(b).degree()==0 for b in F[i+1:])for i,a in enumerate(F))
 D=L0**28*P2p**12*Tnorm**6*H16**4
 assert out[0].gcd(out[1])==D.monic()
 assert [j.degree()for j in out]==[633,502]
 count=Counter()
 for name,poly in [('L',L0),('T',Tnorm),('R',H16)]:
  for f,m in poly.factor()[1]:
   W=fq_default_ctx(modulus=f,var='j');Z=fq_default_poly_ctx(W);u=W.gen()
   def et(c,s=None):
    vc=c.to_dict()
    k=3 if s is None else 2
    pows=[W(1)] if s is None else [s**j for j in range(c.degrees()[3]+1)]
    return Z([sum((W(int(a))*u**e*(pows[d]if s is not None else W(1))for (h,z,r,d,e),a in vc.items()if (d if s is None else r)==i),W(0))for i in range(c.degrees()[k]+1)])
   kk=et(K)
   assert kk.degree()==(2 if name=='L'else 3)
   e0=et(Bs[0])*et(Lr);e1=et(Bs[1])*et(Lr)
   gg=kk.gcd(e0).gcd(e1)
   if name=='L':
    assert gg.degree()==0
   else:
    assert gg.degree()==1
    s=-gg[0]/gg[1]
    if name=='T':
     assert T(s)==0
    else:
     assert et(Lr)(s)==0
     rr=et(R1,s)
     assert rr.degree()==2 and rr.gcd(et(As[0],s)).gcd(et(As[1],s)).degree()==0
   count[name]+=f.degree()
 assert dict(count)=={'L':4,'T':8,'R':16}
 for f,g in zip(out,J):
  assert f.monic()==modat(g,eta).monic()
 for f,g in zip((L0,P2p,Tnorm,H16),(Lq,P2q,ZTq,G16)):
  assert f.monic()==modat(g,eta).monic()
 print('host',eta,': 4 L, 8 T, 16 R leading residues with exact finite-lift checks')

for eta in (216,337,1361,1482):
 verify_strata(1697,eta)
