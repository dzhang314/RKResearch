
from math import comb
from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','z','p'));t,z,p=C.gens();o=C.constant(0);one=C.constant(1)
def prod(*fs):
 a=[one]
 for b in fs:
  d=[o]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):d[i+j]+=x*y
  a=d
 return a
def det(A):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]])for i,h in enumerate(A[0])if h!=0),o)
def divexact(a,b):
 q,r=divmod(a,b);assert r==0;return q
def fs(a):
 return [(str(q) if sum(q.degrees())<=18 else (q.degrees(),len(q.to_dict())),m)for q,m in a.factor()[1]]
D0=[-1,20,-120,300,-330,132]
D=lambda x:sum((a*x**i for i,a in enumerate(D0)),o)
B=[q*t**j for j,q in enumerate(D0)]
D2=D(2*t)
for i,k in ((3,20),(4,-15),(5,3)):B[i]-=D2*k/16
Cs=[o]*5;Cs[-1]=B[5]
for i in (3,2,1,0):Cs[i]=B[i+1]+2*Cs[i+1]
assert B[0]+2*Cs[0]==0
a4=Cs[4]
Q=z*o
for j,a in enumerate(Cs):Q+=a*z**j
rp=[o]*4;rp[3]=Cs[4]
for i in (2,1,0):rp[i]=Cs[i+1]+z*rp[i+1]
assert Cs[0]+z*rp[0]==Q

# z is the sum of the two clean normalized clocks in this calculation.
q0=(8*z-20)/3
rems=[[one,o],[o,one]]
for j in range(2,5):
 old=rems[-1]
 rems.append([-q0*old[1],old[0]+z*old[1]])
A=[sum((a*d[i]for a,d in zip(Cs,rems)),o)for i in (0,1)]
J=A[0].resultant(A[1],'z')

a_drop=[sum((a*d[i]for a,d in zip(Cs[:4],rems[:4])),o)for i in (0,1)]
assert a4.gcd(a_drop[0].resultant(a_drop[1],'z'))==one
J14=divexact(J,t*a4**3)
assert J.degrees()==(30,0,0) and J14.degrees()==(14,0,0)
from flint import fmpz_mod_poly_ctx
def reduce(c,prime):
 return int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
jd=J14.to_dict()
def up(prime):
 U=fmpz_mod_poly_ctx(prime)
 f=U([reduce(jd.get((i,0,0),fmpq(0)),prime)for i in range(15)])
 assert f.degree()==14 and f.gcd(f.derivative()).degree()==0
 return U,f
def sums(sizes):
 out={0}
 for s in sizes:
  out |= {a+s for a in out}
 return out
dlist=[]
for prime in (1609,181):
 U,f=up(prime)
 fs0=f.factor()[1]
 assert all(m==1 for _,m in fs0)
 dlist.append(sorted(a.degree()for a,_ in fs0))
assert dlist==[[1,2,11],[4,10]] and sums(dlist[0])&sums(dlist[1])=={0,14}
print('Exact double-clean scale projection: degree 30, degree-drop excluded, residual degree 14 irreducible.',flush=True)

prime=113
U,f=up(prime)
assert f(40)==0 and f.derivative()(40)!=0
g0=[]
for f0 in A:
 V=f0.compose(C.constant(40),z,p)
 dd=V.to_dict()
 g0.append(U([reduce(dd.get((0,i,0),fmpq(0)),prime)for i in range(4)]))
assert all(g.degree()==3 for g in g0)
assert g0[0].gcd(g0[1])==U.gen()-5
assert (U.gen()**2-5*U.gen()+U([20])*pow(3,-1,113)).roots()==[(62,1),(56,1)] or (
       set(int(x)for x,m in (U.gen()**2-5*U.gen()+U([20])*pow(3,-1,113)).roots() if m==1)=={56,62})
print('Chosen 113-place: scale 40, unique sum 5, two distinct clean clocks 56 and 62.',flush=True)
import sympy as sp
from itertools import combinations
a,b,u,v,x=sp.symbols('a b u v x') # reflected p=a/b, omitted harmonic root u/v
m=113;t=sp.Integer(40);ss=sp.Integer(5);ab=sp.Rational(8*ss-20,3)
D=lambda x:(((((132*x-330)*x+300)*x-120)*x+20)*x-1)
f=x*x*(2-x);WH=x*x*(x-1)*(3*x-7)/3
k=-sp.Rational(3,4)*D(2*t)
l=D(t)*(2-x)-D(2*t)*(x-1)/4
K0=sp.div(D(t*x)-k*WH-f*l,(x-1)*(x-2),x)
assert K0[1]==0
J=sp.Poly(K0[0],x)
def norm(y, *xs):
 return sp.Poly.from_dict({k:int(c.p)*pow(int(c.q),-1,m)%m for k,c in sp.Poly(y,*xs,domain=sp.QQ).terms()},xs,modulus=m).as_expr()
def hom(A):
 return sum((z*u**i*v**(3-i)for i,z in enumerate(reversed(sp.Poly(A,x).all_coeffs()))),sp.S.Zero)
V0=sp.expand(hom(f)*J.as_expr()-hom(J.as_expr())*f)
assert J.eval(0)==-sp.Rational(1,2) and (int(J.eval(2).p)*pow(int(J.eval(2).q),-1,m))%m==73
q,r=sp.div(V0,v*x-u,x,u,v)
assert r==0
q=norm(q,x,u,v)
Rf=norm(f*q.subs(x,2)-4*(x-1)*q,x,u,v)
R=norm(t**3*Rf.subs(x,x/t),x,u,v)

r=sp.Poly(R.subs(x,1-x),x)
d0,d1,d2,d3=r.nth(3),-r.nth(2),r.nth(1),-r.nth(0)
A,B,C=3*a*a,-4*a*b,6*b*b
P=norm(A**3*d0*d0+2*A*A*B*d1*d0+A*B*B*d1*d1+B*B*C*d2*d2+2*B*C*C*d2*d3
     +C**3*d3*d3+d1*d2*(A*B*C+B**3)+d1*d3*(A*C*C+B*B*C)+d2*d0*(A*A*C+A*B*B)
     +d3*d0*(3*A*B*C-B**3),a,b,u,v)
a0,b0=sp.Integer(56),sp.Integer(62)
assert (a0+b0-ss)%m==0 and (int((a0*b0-ab).p)*pow(int((a0*b0-ab).q),-1,m))%m==0
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**i*h*det([r[:i]+r[i+1:] for r in A[1:]])for i,h in enumerate(A[0]))
cases=0
for overlap in ((),(a0,),(b0,),(a0,b0)):
 G=(x-2*t)*(b*(x-1)+a)*R
 for root in (a0,b0):
  if root not in overlap:G*=x-t*root
 G=norm(G,x,a,b,u,v)
 gc=sp.Poly(G,x).all_coeffs()[::-1]
 M=[]
 size=2+len(overlap)
 for j in range(4):
  M.append([])
  for n in range(size):
   expr=sum((g*(sp.Rational(42,i+j+n+1)-1) for i,g in enumerate(gc)),sp.S.Zero)
   if j+n==0:expr-=gc[0]
   M[-1].append(norm(expr,a,b,u,v))
 Dets=[norm(det(rows),a,b,u,v)for rows in combinations(M,size)]
 tests=Dets+[P]+[norm(R.subs(x,t*root),a,b,u,v) for root in overlap]
 for plug,vars in (({b:1,v:1},[a,u]),({b:0,a:1,v:1},[u]),({v:0,u:1,b:1},[a]),({b:0,a:1,v:0,u:1},[])):
  ps=[z.subs(plug)for z in tests]
  if vars:
   gb=sp.groebner(ps,*vars,modulus=m)
   assert list(gb)==[1],(overlap,plug,list(gb))
  else:assert any(int(z)%m!=0 for z in ps),overlap
  cases+=1
assert cases==16
print('All 16 original overlap and projective infinity cases have no residue solution at 113.',flush=True)
