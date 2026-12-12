#!/usr/bin/env python3
# Degree 4/167 guarded small exits and exact original-row degree-79 closure.
import sympy as s
from flint import fmpz_mpoly_ctx, fmpz_poly

t,w,x,z=s.symbols('t w x z')
D5=132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
A=D5.subs(z,2*t); B=D5.subs(z,t); K=264*t**5
hh=2*w**3+(3-40*t)*w*w-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*w-2*K
jnum=w; enum=w*(20*t-s.Rational(3,2)-w)
pp=5*enum*x*x-4*enum*x-6*jnum*x+6*jnum-4*K*x**3+2*K*x*x
aa=(-10*enum+s.Rational(9,2)*jnum+20*K)*x*x+(25*enum-s.Rational(21,2)*jnum-52*K)*x-jnum
qq=K*x*x-enum*x+jnum; U=7*enum-3*jnum-16*K
b0=2*x**4-10*x**3+18*x*x
c0=-x**4+6*x**3-14*x*x+8*x-4
f1=x*x*(x-2)*(3*A*x-16*B+5*A)*w+2*(x*w-1)*pp
f2=2*((enum-2*K)*b0+w*c0)*(x*w-1)+5*A*w*x**3*(x-2)**2
f3=pp**2-2*(x-2)*aa*pp+8*x*(x-2)**2*(x-1)*qq*U

# Symbolic check of the same-clock marker slope simplification.
e,j,h=s.symbols('e j h')
Q=x*x-e*x+j; q2=Q.subs(x,2)
P=5*e*x*x-4*e*x-6*j*x+6*j-4*x**3+2*x*x
kv=(x-2)*(14-3*x*x-3*x)/12+(x-1)*(3*x-7)/3+(x-1)*Q/(3*q2)
dp=-x*(x-2)**2/6
assert s.cancel((12*q2*((x-1)*(kv+P/(12*q2))-s.Rational(5,4)*dp*(x-2))).subs(e,2+h*j)-j*(h*b0+c0)/2)==0

ctx=fmpz_mpoly_ctx.get(('x','t'),'lex')
rows=[]
for f,k,degs in zip((f1,f2),(5,5),((12,15),(15,15))):
 p=s.Poly(s.resultant(hh,f,w),x,t,domain=s.QQ)
 q=p.exquo(s.Poly(t**k,x,t,domain=s.QQ))
 assert (q.degree(x),q.degree(t))==degs
 _,q=q.clear_denoms(convert=True)
 q=q.primitive()[1]
 rows.append(ctx.from_dict({m:int(c) for m,c in q.terms()}))
out=[]
for i,jj,deg in ((0,1,297),):
 ans=rows[i].resultant(rows[jj],'x')
 terms=ans.to_dict()
 assert all(m[0]==0 for m in terms) and max(m[1] for m in terms)==deg
 out.append(fmpz_poly([terms.get((0,h),0) for h in range(deg+1)]))

qq=[a for a,m in out[0].factor()[1]]
Q4,Q79,Q167=[next(a for a in qq if a.degree()==n)for n in (4,79,167)]
from flint import fmpz_mod_poly_ctx
def good(p,tt,q):
 C=fmpz_mod_poly_ctx(p);Q=C([int(v)for v in q.coeffs()])
 assert Q.degree()==q.degree() and Q(tt)==0 and Q.derivative()(tt)!=0
 assert tt!=0 and int(A.subs(t,tt))%p!=0
 return C
C=good(13,8,Q4);Y=C.gen()
q4=s.Poly(528*t**4-528*t**3+180*t*t-24*t+1,t)
hrev=s.cancel(x**3*hh.subs(w,1/x))
assert s.expand(hrev.subs(x,2)+80*t*q4.as_expr())==0
low=[]
for f,degree in ((f1,3),(f2,4)):
 q=s.Poly(f.subs(w,s.Rational(1,2)),x,t,domain=s.QQ).exquo(s.Poly(x-2,x,t,domain=s.QQ))
 assert q.degree(x)==degree
 rq=s.Poly(q.as_expr().subs(t,8),x,domain=s.QQ)
 low.append(C([int(rq.nth(i).p)*pow(int(rq.nth(i).q),-1,13)for i in range(degree+1)]))
assert [u.degree()for u in low]==[3,4] and low[0].gcd(low[1]).degree()==0

def evx(p,t0,row):
 C=fmpz_mod_poly_ctx(p);g=row.to_dict()
 rx=[0]*(int(row.degrees()[0])+1)
 for (i,j),u in g.items():rx[int(i)]+=int(u)*pow(t0,int(j),p)
 return C(rx)
def evw(p,t0,x0,f):
 C=fmpz_mod_poly_ctx(p);q=s.Poly(f.subs({t:t0,x:x0}),w,domain=s.QQ)
 return C([int(q.nth(i).p)*pow(int(q.nth(i).q),-1,p)for i in range(q.degree()+1)])
C=good(17,16,Q167);Y=C.gen();r1,r2=[evx(17,16,r)for r in rows]
assert r1.degree()==12 or r2.degree()==15
assert r1.gcd(r2)==Y-4
fs=[evw(17,16,4,f)for f in (f1,f2,hh)]
assert fs[2].degree()==3 and fs[0].gcd(fs[1]).gcd(fs[2]).degree()==0
C=good(29,8,Q79);Y=C.gen();r1,r2=[evx(29,8,r)for r in rows]
assert r1.degree()==12 and r1.gcd(r2)==Y-18
fs=[evw(29,8,18,f)for f in (f1,f2,hh)]
assert fs[2].degree()==3 and fs[0].gcd(fs[1]).gcd(fs[2])==Y-3
tt=C(8)[0];ww=C(3)[0];j0=ww/(264*tt**5);e0=j0*(20*tt-3*C(2)[0]**-1-ww)
assert sorted((int(x),m)for x,m in (Y**2-e0*Y+j0).roots())==[(5,1),(26,1)]
print('Silent affine distinct inlet, common late clock: degree-4 and 167 fields excluded; a single guarded place of degree 79 recovers all receiver labels.')
def betaA(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def ggA(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)


from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations
from functools import reduce
from math import lcm
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

def inverse(A):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for i in range(n):
  c=next((k for k in range(i,n) if M[k][i]!=0),None)
  if c is None:return None
  M[i],M[c]=M[c],M[i]
  u=M[i][i];M[i]=[j/u for j in M[i]]
  for c in range(n):
   if c!=i:
    u=M[c][i];M[c]=[p-u*q for p,q in zip(M[c],M[i])]
 return [q[n:]for q in M]
def solveMat(A,g):
 B=inverse(A)
 if B is None:return None
 return [sum((u*v for u,v in zip(r,g)),F(0))for r in B]
def betaA(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def ggA(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)

def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def main(p,t0,y0,w00,sl,extension):
 global F,Z,X,zero,count
 F=fq_default_ctx(p,extension,var='u');Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
 t=F(t0); y=F(y0); w0=F(w00); S,L=[F(s)for s in sl]
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 A=d5(2*t);B=d5(t)
 P=-4*d5(t*X)/(3*A)
 m=F(1)/3+(A+4*B)*(X-2)/(3*A)
 D=-3*X+(16*B-5*A)/A
 N,rm=divmod(12*P+X**3*(3*X**2-15*X+20),X-2);assert rm==0
 e=S+L;j=S*L
 G=F(y0);anycase=False
 K0,K1,AA,BB,EE,FF=old(S,L)
 vy=N(y)/D(y);wy=W(y,vy)
 ell=[(a(y)+b(y)*vy)/(K0(y)+K1(y)*vy)for a,b in zip(AA,BB)]
 Wbase0=W(X,F(0));Wv=W(X,F(1))-Wbase0
 delta=lambda x,v:5*(x-2)*(v-f(x))/4
 # Two virtual clocks with the original affine marker line at y.
 delta0,delta1=[delta(y,v)for v in (F(0),F(1))]
 mk=lambda v:P(y)-m(y)*v
 def ebase(i,v,w):
  return EE[i](y)+FF[i](y)*v+int(i==2)*(w-W(y,v))
 mat=[]
 for i,l in enumerate(ell):
  def corr(v,d):return ebase(i,v,mk(v))-(X-2)*l*d
  mat.append([BB[i]-l*K1,corr(F(0),delta0),corr(F(1),delta1),AA[i]-l*K0])
 mat.append([(X-2)*D,Z(12*delta0),Z(12*delta1),-(X-2)*N])
 det10=det(mat)
 d10,rem=divmod(det10,(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2)
 assert rem==0 and det10.degree()==9 and d10.degree()==2
 assert len(d10.roots())==2 and all(mul==1 for x,mul in d10.roots())
 def solve_mat(A,c):
  IM=inverse(A)
  if IM is None:return None
  return [sum((v*b for v,b in zip(row,c)),F(0))for row in IM]
 def rref(A,x):
  from itertools import combinations
  for rows in combinations(A,3):
   sol=solve_mat([[u(x)for u in row[:3]]for row in rows],[-row[3](x)for row in rows])
   if sol is not None:
    assert all(sum((u(x)*v for u,v in zip(row[:3],sol)),row[3](x))==0 for row in A)
    return sol
 for xx0 in (F(1),S,L):
  assert rref(mat,xx0)is not None
 for xx,n in d10.roots():
  M=rref(mat,xx)
  assert M is not None
  v10,s0,s1=M;w10=W(xx,v10)+s0*delta0+s1*delta1
  def lag(a,c):
   return sum((c*(X-b)*(X-d)*(X-e)/((a-b)*(a-d)*(a-e))
             for a,b,d,e,c in [(a,*[v for v in (F(1),F(2),S,L)if v!=a],c)]),zero)
  lay=[F(1),F(2),S,L]
  R0=sum((lag(a,b)for a,b in zip(lay,[F(1),F(-4),f(S),f(L)])),zero)
  R1=sum((lag(a,b)for a,b in zip(lay,[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])),zero)
  Ru=sum((lag(a,b)for a,b in zip(lay,[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])),zero)
  eq=lambda y,v,w:[v*R1(y)-3*y*w/2,v*Ru(y)+(y-2)*w]
  psi=lambda y,v:v*v-v*R0(y)
  sqM=[eq(y,vy,wy),eq(xx,v10,w10)]
  sol=solve_mat(sqM,[psi(y,vy),psi(xx,v10)])
  assert sol is not None
  k,u=sol;R3=R0+k*R1+u*Ru;q=-3*k*X/2+u*(X-2)
  vz=R3(y)-q(y)*m(y)-vy;wz=mk(vz)
  assert vz!=vy
  tau9=(s1-(s0+s1)*vy)/(vz-vy);tau8=s0+s1-tau9

  Nt=[(y,vy,wy),(y,vz,wz),(xx,v10,w10)]
  # Undo the virtual blend and use the actual ninth driver surplus.
  tau98=(wz-W(y,vz))/delta(y,vy)
  assert tau98!=0 and vy!=vz
  for i,l in enumerate(ell):
   assert AA[i](y)+BB[i](y)*vz-l*(K0(y)+K1(y)*vz)+tau98*(ebase(i,vy,wy)-l*(y-2)*delta(y,vy))==0
  aa=[]
  Dt=[delta(z,v)for z,v,w in Nt]
  def ec(i,z,v,w):
   return EE[i](z)+FF[i](z)*v+int(i==2)*(w-W(z,v))-(X-2)*ell[i]*delta(z,v)
  for i,l in enumerate(ell):
   b0,rm=divmod(BB[i]-l*K1,X-2); assert rm==0
   a0,rm=divmod(AA[i]-l*K0,X-2); assert rm==0
   aa.append([b0,*[ec(i,z,v,w)for z,v,w in Nt],a0])
  aa.append([D,*[Z(12*de)for de in Dt],-N])
  den=det([r[:4]for r in aa])
  num=det([[-r[4],*r[1:4]]for r in aa])
  DD,rm=divmod(den,X-y);ND,rm2=divmod(num,X-y)
  assert rm==rm2==0
  assert DD.degree()==1 and ND.degree()==4 and DD.gcd(ND).degree()==0
  sq11=ND**2-ND*DD*R3-q*DD*(P*DD-m*ND)
  fo=(X-1)*(X-S)*(X-L)*(X-xx)
  N11,rm=divmod(sq11,fo)
  assert rm==0
  assert sq11.degree()==8 and N11.degree()==4 and all(DD(z)!=0 for z in (F(1),S,L,xx))
  base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f(S),wh(S)),(L,f(L),wh(L))]
  M=[[b[i]for b in [betaA(x,v)for x,v,w in base]]for i in range(5)]
  IM=inverse(M);assert IM is not None
  def fit(fun):
   vals=[fun(x,v,w)for x,v,w in base]
   return [sum((vals[i]*IM[i][j]for i in range(5)),F(0))for j in range(5)]
  def phi(x):
   Tx=t*x
   return 132*Tx**7/7-330*Tx**6/6+300*Tx**5/5-120*Tx**4/4+20*Tx**3/3-Tx**2/2
  assert len(N11.roots())==4 and all(mul==1 for x11,mul in N11.roots())
  for x11,mul in N11.roots():
   rr=solve_mat([[v(x11)for v in row[:4]]for row in aa],[-row[4](x11)for row in aa])
   assert rr is not None
   v11=rr[0];t11=[(x11-2)*v for v in rr[1:]]
   w11=P(x11)-m(x11)*v11
   assert w11==W(x11,v11)+sum((a*b for a,b in zip(t11,Dt)),F(0))
   assert v11**2-v11*R3(x11)-q(x11)*w11==0
   nds=base+Nt+[(x11,v11,w11)]
   nt=[[],[],[],[],[],[],[tau98],[tau8,tau9],t11]
   im7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)] for x,v,w in nds]
   assert inverse(im7)is not None
   don=nds[5:]
   mat12=[]
   for i,l in enumerate(ell):
    mat12.append([BB[i]-l*K1,*[ec(i,zz,v,w)for zz,v,w in don],AA[i]-l*K0])
   mat12.append([(X-2)*D,*[Z(12*delta(zz,v))for zz,v,w in don],-(X-2)*N])
   for idx,fn in enumerate([lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w]):
    ft=fit(fn); sigma=lambda x:x**7/7 if idx==0 else x*0
    F0=dot(ft,ggA(X,F(0)));FV=dot(ft,ggA(X,F(1)))-F0
    dF=[(fn(zz,v,w)-dot(ft,betaA(zz,v)))[0]for zz,v,w in don]
    vals=[F0(zz)+FV(zz)*v+sum((a*b for a,b in zip(taps,dF)),F(0))-sigma(zz) for (zz,v,w),taps in zip(nds,nt)]
    ps=solve_mat(im7,vals);assert ps is not None
    p4=Z(ps[:5]);q2=Z(ps[5:8]);ja=phi(X)*ps[8]
    D0=F0-sigma(X)-Wbase0*q2-ja;D1=FV-p4-Wv*q2
    mat12.append([D1,*[v0-delta(zz,v)*q2 for (zz,v,w),v0 in zip(don,dF)],D0])
   mm=det([r for n,r in enumerate(mat12)if n!=4])
   cut=(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2*(X-xx)*(X-x11)
   res,rmm=divmod(mm,cut)
   assert rmm==0 and mm.degree()==11 and res.degree()==2
   assert len(res.roots())==2 and all(mu==1 for v,mu in res.roots()) and res(x11)==0
   from itertools import combinations
   def rr5(x0):
    for k in combinations(range(7),5):
     rows=[mat12[i]for i in k]
     mat=[[v(x0)for v in row[:5]]for row in rows]
     vs=solve_mat(mat,[-row[5](x0)for row in rows])
     if vs is not None:return vs,rows,mat
    return None,None,None
   assert all(rr5(zz)[0]is not None for zz in (F(1),S,L,xx,x11))
   for vv,mul in res.roots():
    u,sub,locmat=rr5(vv)
    assert u is not None
    Vv=u[0];Wv1=P(vv)-m(vv)*Vv
    rr2=Vv**2-Vv*R3(vv)-q(vv)*Wv1
    assert (rr2==0)==(vv==x11)
    if vv==x11:
     ud=solve_mat(locmat,[-sum((a.derivative()(vv)*b for a,b in zip(row[:5],u)),row[5].derivative()(vv))for row in sub])
     dV=ud[0];dW=P.derivative()(vv)-m.derivative()(vv)*Vv-m(vv)*dV
     DD2=2*Vv*dV-dV*R3(vv)-Vv*R3.derivative()(vv)-q.derivative()(vv)*Wv1-q(vv)*dW
     assert DD2!=0
   count+=1
count=0
for sl in ([26,5],[5,26]):main(29,8,18,3,sl,8)
assert count==16
print('Silent affine distinct inlet, common late clock: all sixteen original twelfth configurations in degree 79 excluded.')
