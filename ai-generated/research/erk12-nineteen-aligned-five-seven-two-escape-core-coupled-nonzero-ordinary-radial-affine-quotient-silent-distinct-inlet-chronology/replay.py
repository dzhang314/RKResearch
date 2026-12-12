#!/usr/bin/env python3
# Generic exact old-frame identities, with no origin condition on the square.
from sympy import symbols, Rational as R, expand, cancel, rem, Poly
X,V,Z,e,j,L=symbols('X V Z e j L')
Q=X*X-e*X+j; Q2=Q.subs(X,2)
T=3*X*X-15*X+20; f=X*X*(2-X); g=V-f
wh=X*X*(X-1)*(3*X-7)/3
Wv=(14-3*X*X-3*X)/12
W=-X**3*T/12+V*Wv
f0=X**5;f1=X*X*V
old=X*(X-1)*(X-2)*Q
ba=[X,X*X,X**3,V,X**4+(X-1)*V/5]
gg=[(X*X-V)/2,(X**3-V)/3,(X**4+(X-2)*V)/4,(1-X)*V,(X**5+V*(X*X+X-3))/5]
def fit(H,slope):
    rr=rem(expand(H-slope*f),old,X)
    top=R(5,4)*Poly(rr,X).nth(4)
    pp=Poly(expand(rr-(X-2)*top*f/5),X)
    return [pp.nth(1),pp.nth(2),pp.nth(3),slope-top/5,top]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
b0=fit(X**5,0); b1=fit(X*X*f,4); bW=fit(wh,-R(1,3))
bd=fit((X-1)*f,1)
delta=cancel((X-1)*V-dot(bd,ba))
assert cancel(delta-R(5,4)*(X-2)*g)==0 and cancel(dot(bd,gg)-W)==0

Kf=-X*X*(X-2)*(X-1)*Q/(3*Q2)
Kv=(X-2)*Wv+(X-1)*(3*X-7)/3+(X-1)*Q/(3*Q2)
K=Kf+Kv*g
Gp=-(X-1)*(3*X-7)/3-(X-1)*Q/(3*Q2)
assert cancel(K-((X-2)*W-V*Gp))==0
assert Gp.subs(X,1)==0 and cancel(Gp.subs(X,2))==0
assert cancel(Gp+(X-1)*(3*X-7)/3+(X-1)*Q/(3*Q2))==0
Dplus=-X*(X-2)**2*g/6
D0=-(X-2)*(2*X**2+(2-3*e)*X+3*j)*g/12
DW=K-R(3,2)*Dplus
for aa,base,const,sigma in [(D0,b0,-1,X**6/6),(Dplus-D0,b1,3,0),(DW,bW,0,0)]:
    v0=cancel((dot(base,gg)-sigma-const*W-aa)/V)
    assert not v0.has(V) and Poly(v0,X).degree()<=3
    assert cancel(aa.subs(X,2))==0
    assert cancel(aa.subs(V,f).subs(X,1))==0
    assert cancel(rem(cancel(aa.subs(V,f)),Q,X))==0
assert cancel(D0.subs(X,0)-j*V/2)==0 and cancel(K.subs(X,0)+j*V/(3*Q2))==0

E0=f0-dot(b0,ba)+delta
E1=f1-dot(b1,ba)-3*delta
EW=W-dot(bW,ba)
Eplus=E0+E1-(Z-2)*L*delta
EC=R(3,2)*(f0+f1)+W-dot([R(3,2)*(a+b)+c for a,b,c in zip(b0,b1,bW)],ba)-(Z+1)*delta
assert cancel(Eplus-g*((X-1)*(X-2)-R(5,4)*(Z-2)*(X-2)*L))==0
assert cancel(Eplus.subs({X:0,Z:0,L:0})-2*V)==0
assert cancel(EC-R(5,4)*(X-Z)*(X-2)*g)==0
print('Silent affine distinct inlet: exact harmonic, origin, sum and combined donor identities verified.')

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

scale=out[0]
Q4=fmpz_poly([1,-24,180,-528,528])
core,rr=divmod(scale,fmpz_poly([0,1])**15*Q4**9)
assert rr.is_zero() and core.degree()==246
facts=core.factor()[1]
assert sorted((f.degree(),m)for f,m in facts)==[(79,1),(167,1)]
Q79,Q167=[next(f for f,m in facts if f.degree()==n)for n in (79,167)]
from flint import fmpz_mod_poly_ctx
for f,p in ((Q4,7),(Q79,683),(Q167,1427)):
 C=fmpz_mod_poly_ctx(p)
 q=C([int(c)for c in f.coeffs()])
 assert q.degree()==f.degree() and q.is_irreducible()
 # The clock resultants do not both vanish identically over any scale field.
 nz=False
 for row in rows:
  term=row.to_dict()
  for i in range(max(k for k,n in term)+1):
   cj=fmpz_poly([term.get((i,j),0)for j in range(max(n for k,n in term)+1)])
   if not (cj%f).is_zero():nz=True
 assert nz
print('Silent affine distinct inlet: exact same-clock projection leaves finite irreducible scale fields of degrees 4, 79 and 167.')
