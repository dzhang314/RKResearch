#!/usr/bin/env python3
# Exact elimination and original tenth at a shared late pair.
from sympy import Rational as R, symbols,Poly,QQ,resultant,factor_list,expand
from flint import fmpz_mpoly_ctx, fmpz_poly
t,w,x,z=symbols('t w x z')
D5=132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
A=D5.subs(z,2*t);B=D5.subs(z,t);K=264*t**5
Hq=528*t**4-528*t**3+180*t*t-24*t+1
Ht=40*t*Hq
h2=-12*(4752*t**5-5720*t**4+2400*t**3-480*t**2+40*t-1)
W=2*w-1
jd=w*W;ed=2*K*W+w*(W-Ht)/2
Pd=(5*x*x-4*x)*ed+(-6*x+6)*jd+(-4*x**3+2*x*x)*K*W
Ad=(-10*ed+R(9,2)*jd+20*K*W)*x*x+(25*ed-R(21,2)*jd-52*K*W)*x-jd
Qd=K*x*x*W-x*ed+jd; Ud=7*ed-3*jd-16*K*W
b0=2*x**4-10*x**3+18*x*x;c0=-x**4+6*x**3-14*x*x+8*x-4
alf=(8*(ed*w+K*W)-h2*w*W)
F1=x*(x-2)*((A*(3*x*x+9*x-4)-16*B)*w*W-(x-1)*alf)+2*(x*w-1)*Pd
F2=((W-Ht)*b0+2*W*c0)*(x*w-1)+5*A*W*x**3*(x-2)**2
F3=Pd**2-2*(x-2)*Ad*Pd+8*x*(x-2)**2*(x-1)*Qd*Ud
F1=Poly(F1,w,x,t,domain=QQ).exquo(Poly(w,w,x,t,domain=QQ)).as_expr()
F3=Poly(F3,w,x,t,domain=QQ).exquo(Poly(w,w,x,t,domain=QQ)).as_expr()

assert [Poly(f,w,x,t).degree_list() for f in (F1,F2,F3)]==[(2,4,5),(2,5,5),(3,6,10)]
ctx=fmpz_mpoly_ctx.get(('x','t'),'lex')
Fx=[]
for f,g,raw,cut,final in (
 (F1,F2,(17,15),x**3*(x-2)**4*t*Hq,(10,10)),
 (F1,F3,(22,25),x**2*(x-2)**4*t**2*Hq**2,(16,15)),
 (F2,F3,(26,25),x**2*(x-2)**4*t**2*Hq**2,(20,15))):
 rr=Poly(resultant(f,g,w),x,t,domain=QQ)
 assert rr.degree_list()==raw
 zz=rr.exquo(Poly(cut,x,t,domain=QQ))
 assert zz.degree_list()==final
 _,zz=zz.clear_denoms(convert=True)
 Fx.append(ctx.from_dict({m:int(u) for m,u in zz.primitive()[1].terms()}))
out=[]
for i,j,deg in ((0,1,250),(0,2,290),(1,2,450)):
 rr=Fx[i].resultant(Fx[j],'x').to_dict()
 assert all(a==0 for a,b in rr) and max(b for a,b in rr)==deg
 out.append(fmpz_poly([rr.get((0,i),0)for i in range(deg+1)]))
dd=out[0].gcd(out[1]).gcd(out[2])
Q11,rem=divmod(dd,fmpz_poly([0,1])**10*fmpz_poly([1,-24,180,-528,528])**2)
assert rem.is_zero() and Q11.degree()==111
Q11=Poly.from_list([int(v) for v in reversed(Q11.coeffs())],t).primitive()[1]
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from functools import reduce
Cp=fmpz_mod_poly_ctx(347); qbar=Cp([int(Q11.nth(i))for i in range(112)])
assert qbar.degree()==111 and qbar.is_irreducible()
print('Active quadratic equal receivers: exact 250/290/450 resultants leave a single irreducible degree-111 scale field.')

p=43;t0=20
C=fmpz_mod_poly_ctx(p);qbar=C([int(Q11.nth(i))for i in range(112)])
assert qbar.degree()==111 and qbar(t0)==0 and qbar.derivative()(t0)!=0
assert t0!=0 and int(A.subs(t,t0))%p!=0 and int(Hq.subs(t,t0))%p!=0
def at_t(poly):
 coeff=[0]*(int(poly.degrees()[0])+1)
 for (a,b),u in poly.to_dict().items():coeff[int(a)]+=int(u)*pow(t0,int(b),p)
 return C(coeff)
xp=[at_t(q)for q in Fx]
assert xp[0].degree()==10
xg=xp[0].gcd(xp[1]).gcd(xp[2])
assert xg==C([-8,1])
y0=8
def at_xy(poly):
 q=Poly(poly,w,domain=QQ[t,x])
 return C([int(v.p)*pow(int(v.q),-1,p) for v in [q.nth(i).subs({x:y0,t:t0}) for i in range(q.degree()+1)]])
wf=[at_xy(q)for q in (F1,F2,F3)]
assert wf[1].degree()==2
wg=wf[0].gcd(wf[1]).gcd(wf[2])
assert wg==C([-31,1])
w0=31
Wc=2*w0-1;rr=pow(w0,-1,p);Kc=264*pow(t0,5,p)%p
jc=w0*pow(Kc,-1,p)%p
xic=(1-40*t0*int(Hq.subs(t,t0))*pow(Wc,-1,p))*pow(2,-1,p)%p
ec=(2+jc*xic)%p
Y=C.gen();sl=[int(v)for v,m in (Y**2-ec*Y+jc).roots() if m==1]
assert sorted(sl)==[4,19] and len(set([0,1,2,y0,*sl]))==6
print('Active quadratic equal receivers: simple place above 43 recovers the unique original common clock and third harmonic root.')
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
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows
def process(p,t0,y0,w0,sl):
 global F,Z,X,zero
 F=fq_default_ctx(p,1,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen(); zero=Z(0)
 tt=F(t0);y=F(y0);wr=F(w0);rt=1/wr;k=264*tt**5;S,L=[F(z)for z in sl]
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 aa=d5(2*tt);bb=d5(tt);e=S+L;j=S*L
 assert j==wr/k
 h2=-12*(4752*tt**5-5720*tt**4+2400*tt**3-480*tt**2+40*tt-1)
 alpha=(8*k*(e+rt)-h2)/aa
 DD=-3*X**2+(-9+alpha)*X+4+16*bb/aa-alpha
 m=F(2)/3+(2*aa+4*bb)*(X-2)/(3*aa)+alpha*(X-1)*(X-2)/12
 P=-4*X*d5(tt*X)/(3*aa)
 NN,rr=divmod(12*P+X**4*(3*X**2-15*X+20),X-2);assert rr==0
 Q=(X-S)*(X-L);U=7*e-3*j-16;assert U!=0 and Q(2)!=0
 RR=f(X)+2*X*(X-1)*(X-2-U)/U
 qq=6*Q(2)*X/U
 vy=NN(y)/DD(y);vz=RR(y)-qq(y)*m(y)/y-vy
 assert vz!=vy and vy!=0 and vz!=0
 wy=W(y,vy);wz=(P(y)-m(y)*vz)/y
 inc=wz-W(y,vz)
 dy,dz=[5*(y-2)*(v-f(y))/4 for v in (vy,vz)]
 assert dy!=0
 tau=inc/dy
 assert tau!=0 and DD(y)*(y-2)*(vz-vy)/12+y*tau*dy==0
 assert vy*vy-vy*RR(y)-qq(y)*wy==0 and vz*vz-vz*RR(y)-qq(y)*wz==0
 K0,K1,AA,BB,EE,FF=old(S,L)
 ky=K0(y)+vy*K1(y);kz=K0(y)+vz*K1(y);assert ky!=0
 li=[(a(y)+vy*b(y))/ky for a,b in zip(AA,BB)]
 mat=[]
 for i,(a,b,e0,f0,l) in enumerate(zip(AA,BB,EE,FF,li)):
   ey=e0(y)+f0(y)*vy
   ez=e0(y)+f0(y)*vz+int(i==2)*inc
   assert a(y)+vz*b(y)-l*kz+tau*(ey-l*(y-2)*dy)==0
   mat.append([b-l*K1,ey-l*(X-2)*dy,ez-l*(X-2)*dz,a-l*K0])
 mat.append([(X-2)*DD,12*X*dy,12*X*dz,-(X-2)*NN])
 D10=det(mat)
 cut=X*(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2
 res,rem=divmod(D10,cut)
 assert rem==0 and D10.degree()==10 and res.degree()==2 and res.monic()==X**2+8*X+36
 for x,v0 in [(F(0),F(0)),(F(1),F(1)),(S,f(S)),(L,f(L))]:
  rank,ms=reduce_rows([[j(x)for j in row]for row in mat])
  assert rank==3 and [-ms[k][3]for k in range(3)]==[v0,F(0),F(0)]
 assert rem==0 and res.degree()==2
 assert sorted((int(x),mu)for x,mu in res.roots())==[(14,1),(21,1)]
 ss=[]
 for x,mu in res.roots():
  rank,ms=reduce_rows([[j(x)for j in row]for row in mat])
  assert rank==3 and ms[3][3]==0
  v,Ty,Tz=[-ms[k][3]for k in range(3)]
  wb=W(x,v)+Ty*dy+Tz*dz
  ss.append((int(x),int(v*v-v*RR(x)-qq(x)*wb)))
 assert sorted(ss)==[(14,2),(21,35)]
for SL in permutations(sl):
 process(p,t0,y0,w0,SL)
print('Active quadratic equal receivers: old rank-three duplicates and the two residual stage-ten square failures checked in both frames.')
