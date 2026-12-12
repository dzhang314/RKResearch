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


from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq,fmpz_poly
eta=fmpq(1,2)
C=fmpq_mpoly_ctx.get(('h','z','r','S','t'))
h,z,r,S,t=C.gens(); one=C.constant(1); nil=C.constant(0)
iv=lambda v:fmpq(1,v)
Fp=fmpq_poly
g5=Fp([-1,20,-120,300,-330,132]); pp,rem=divmod(g5,Fp([-eta,1])); assert rem==0
P=lambda X:sum((a*X**i for i,a in enumerate(pp.coeffs())),nil)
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
 u=lambda v:C.from_dict({(0,i,j,k,0):q for (i,j,k),q in v})
 q0,rx=divmod(u(a)*P(2*t)+u(b)*P(t*z),(z-2)*(z-S)*(z-r))
 assert q0.degrees()[1]<=2
 Q.append(q0)
Fr=F(1-h); Fr0=exact(Fr,h-(1-eta))
Fco=[Fr.to_dict().get((i,0,0,0,0),0)for i in range(7)]
L=sum((a*sum((h**(i-j-1)*iv(j+1)for j in range(i)),nil)for i,a in enumerate(Fco)if i),nil)-iv(42)*exact(Fr-1,h)
E4=(h-1)*(h-1+2*t)*(h-1+S*t)*(h-1+r*t)
H0=(h*h*(h-(1-eta))*L*E4)%Fr0
H1=h*H0%Fr0;H2=h*H1%Fr0
rd=lambda g,j:C.from_dict({(0,b,c,d,e):v for (a,b,c,d,e),v in g.to_dict().items()if a==j})
d=rd(H0,3)*rd(H1,4)-rd(H0,4)*rd(H1,3)
u=rd(H0,3)*rd(H2,4)-rd(H0,4)*rd(H2,3)
v=rd(H1,3)*rd(H2,4)-rd(H1,4)*rd(H2,3)
H=d*(1-t*z)**2-u*(1-t*z)+v
assert [f.degrees()for f in (K,R1,*Q,H)]==[(0,0,0,3,4),(0,0,3,5,4),(0,2,2,4,4),(0,2,6,10,4),(0,2,2,2,8)]
def pn(g):return Fp([g.to_dict().get((0,0,0,0,j),0)for j in range(g.degrees()[4]+1)])
out=[]; Bs=[]; As=[]
for lab,i,j in [('Q0Q1',Q[0],Q[1]),('Q0H',Q[0],H)]:
 A=i.resultant(j,'z')
 B2=R1.resultant(A,'r')
 J=K.resultant(B2,'S')
 jj=pn(J)
 out.append(jj); Bs.append(B2); As.append(A)
assert [f.degree() for f in out]==[633,502]
print('nested exact resultants: degrees 633 and 502')
coef=lambda f,k,i:C.from_dict({tuple(0 if a==k else h for a,h in enumerate(e)):v for e,v in f.to_dict().items()if e[k]==i})
g=out[0].gcd(out[1])

def slice_coeff(g,j):
 d=g.to_dict()
 out=[[] for i in range(g.degrees()[j]+1)]
 for e,v in d.items():
  assert all(e[k]==0 for k in range(4) if k!=j)
  out[e[j]].append((e[4],v))
 return [Fp([next((v for k,v in pts if k==i),0)for i in range(max([k for k,v in pts],default=-1)+1)])for pts in out]
def over_factor(f):
 f=Fp(f.coeffs()); f=f/f[f.degree()]
 zero=Fp([]); one=Fp([1])
 red=lambda x:x%f
 def inv(x):
  g,a,b=x.xgcd(f)
  assert g.degree()==0 and g[0]!=0 and red(x*a)==g
  return red(a/g[0])
 def trim(x):
  while x and x[-1]==0: x.pop()
  return x
 def gg(a,b):
  a=trim([red(x)for x in a]);b=trim([red(x)for x in b])
  while b:
   q=inv(b[-1])
   while len(a)>=len(b) and a:
    df=len(a)-len(b); c=red(q*a[-1])
    for j,v in enumerate(b):a[df+j]=red(a[df+j]-c*v)
    trim(a)
   a,b=b,a
  if not a:return a
  q=inv(a[-1])
  return [red(x*q)for x in a]
 def ev(g,j,val):
  a=zero
  for c in reversed(slice_coeff(g,j)):
   a=red(a*val+c)
  return a
 return gg,ev,red
def S_gcd_at(f):
 gg,ev,red=over_factor(f)
 k=slice_coeff(K,3)
 bm=gg(gg(k,slice_coeff(Bs[0],3)),slice_coeff(Bs[1],3))
 return bm,gg,ev,red

def slice_r_at(G,sval,red):
 dct={}
 for (i,j,rp,sp,tp),a in G.to_dict().items():
  assert i==j==0
  dct.setdefault((rp,sp),{})[tp]=a
 d=G.degrees()
 polys={ij:Fp([cc.get(k,0)for k in range(max(cc)+1)])for ij,cc in dct.items()}
 out=[]
 for i in range(d[2]+1):
  acc=Fp([])
  for j in range(d[3],-1,-1):
   acc=red(acc*sval+polys.get((i,j),Fp([])))
  out.append(acc)
 return out
assert sorted((f.degree(),m)for f,m in g.numer().factor()[1])==[(4,12),(4,28),(8,6),(16,4)]
for ff,m in sorted(g.numer().factor()[1],key=lambda a:a[1],reverse=True):
 ff=Fp(ff.coeffs())
 if m==12:
  assert ff.gcd(pn(P(2*t))).degree()==4
  print('degree-four scale factor is exactly P(2t)')
 elif m==28:
  assert ff.gcd(pn(coef(K,3,3))).degree()==4
  yy,_,_,_=S_gcd_at(ff)
  assert len(yy)==1 and yy[0]==1
  print('degree-four K-leading factor leaves no finite S')
 elif m==6:
  yy,gg,ev,red=S_gcd_at(ff)
  assert len(yy)==2 and yy[-1]==1
  s0=-yy[0]
  assert red(3*s0*s0-15*s0+20)==0
  print('degree-eight scale factor forces 3S^2-15S+20=0 exactly')
 elif m==4:
  yy,gg,ev,red=S_gcd_at(ff)
  assert len(yy)==2 and yy[-1]==1
  s0=-yy[0]
  assert ev(coef(R1,2,3),3,s0)==0
  assert ev(coef(R1,2,2),3,s0)!=0
  vals=[slice_r_at(G,s0,red)for G in (R1,*As)]
  gg0=gg(gg(vals[0],vals[1]),vals[2])
  assert gg0==[Fp([1])]
  print('degree-sixteen scale factor: true quadratic R1 and constant exact finite-r gcd')
 else: raise AssertionError(m)
