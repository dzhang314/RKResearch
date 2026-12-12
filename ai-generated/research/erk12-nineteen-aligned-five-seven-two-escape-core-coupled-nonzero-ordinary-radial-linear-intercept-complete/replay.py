#!/usr/bin/env python3
# Complete characteristic-zero eliminations, with only the stated exact nonzero factors removed.
import sympy as s
from flint import fmpz_mpoly_ctx, fmpz_poly

t,w,x,z=s.symbols('t w x z')
D5=132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
A=D5.subs(z,2*t); B=D5.subs(z,t); K=264*t**5
h1=4*(9504*t**5-13200*t**4+7200*t**3-1920*t**2+200*t-7)
h2=-12*(4752*t**5-5720*t**4+2400*t**3-480*t**2+40*t-1)
hh=8*w**3+h1*w*w+h2*w-8*K
jnum=w; enum=w*(-h1/8-w)
pp=5*enum*x*x-4*enum*x-6*jnum*x+6*jnum-4*K*x**3+2*K*x*x
aa=(-10*enum+s.Rational(9,2)*jnum+20*K)*x*x+(25*enum-s.Rational(21,2)*jnum-52*K)*x-jnum
qq=K*x*x-enum*x+jnum; U=7*enum-3*jnum-16*K
b0=2*x**4-10*x**3+18*x*x
c0=-x**4+6*x**3-14*x*x+8*x-4
f1=x*(x-2)*(A*(3*x*x+9*x-4)-16*B)*w+2*(x*w-1)*pp
f2=2*((enum-2*K)*b0+w*c0)*(x*w-1)+5*A*w*x**3*(x-2)**2
f3=pp**2-2*(x-2)*aa*pp+8*x*(x-2)**2*(x-1)*qq*U

# Symbolic check of the same-clock marker slope simplification.
e,j,h=s.symbols('e j h')
Q=x*x-e*x+j; q2=Q.subs(x,2)
P=5*e*x*x-4*e*x-6*j*x+6*j-4*x**3+2*x*x
kv=(x-2)*(14-3*x*x-3*x)/12+(x-1)*(3*x-7)/3+(x-1)*Q/(3*q2)
dp=-x*(x-2)**2/6
assert s.cancel((12*q2*((x-1)*(kv+P/(12*q2))-s.Rational(5,4)*dp*(x-2))).subs(e,2+h*j)-j*(h*b0+c0)/2)==0

# The original equal-clock coefficients, independent of the terminal marker.
V,l=s.symbols('V l')
fb=x*x*(2-x)
L0=x*(x-1)*(x-2)*Q
def fit(obs,clock_two_slope):
 rr=s.rem(s.expand(obs-clock_two_slope*fb),L0,x)
 b5=s.Rational(5,4)*s.Poly(rr,x).nth(4)
 bp=s.Poly(s.expand(rr-(x-2)*b5*fb/5),x)
 return [bp.nth(1),bp.nth(2),bp.nth(3),clock_two_slope-b5/5,b5]
def dot(weights):
 return sum(a*b for a,b in zip(weights,[x,x*x,x**3,V,x**4+(x-1)*V/5]))
delta=(x-1)*V-dot(fit((x-1)*fb,1))
e0=x**5-dot(fit(x**5,0))+delta
e1=x*x*V-dot(fit(x*x*fb,4))-3*delta
RF=(2*x*x+(2-3*e)*x+3*j)/(2*x*(x-2))
assert s.cancel(delta-s.Rational(5,4)*(x-2)*(V-fb))==0
assert s.cancel(e0-RF*(e0+e1)-x*(x-2)*(x-1)*Q-P*(V-fb)/(4*x))==0
assert s.cancel(e0+e1-l*(x-2)*delta-(V-fb)*((x-1)*(x-2)-s.Rational(5,4)*l*(x-2)**2))==0
print('Linear-intercept same clock: original combined donor and calibrated sum identities verified.')

ctx=fmpz_mpoly_ctx.get(('x','t'),'lex')
rows=[]
for f,k,degs in zip((f1,f2,f3),(5,5,10),((12,15),(15,15),(18,20))):
 p=s.Poly(s.resultant(hh,f,w),x,t,domain=s.QQ)
 q=p.exquo(s.Poly(t**k,x,t,domain=s.QQ))
 assert (q.degree(x),q.degree(t))==degs
 _,q=q.clear_denoms(convert=True)
 q=q.primitive()[1]
 rows.append(ctx.from_dict({m:int(c) for m,c in q.terms()}))
out=[]
for i,jj,deg in ((0,1,340),(0,2,450),(1,2,510)):
 ans=rows[i].resultant(rows[jj],'x')
 terms=ans.to_dict()
 assert all(m[0]==0 for m in terms) and max(m[1] for m in terms)==deg
 out.append(fmpz_poly([terms.get((0,h),0) for h in range(deg+1)]))
g=out[0].gcd(out[1]).gcd(out[2])
quartic=fmpz_poly([1,-24,180,-528,528])
expected=fmpz_poly([0,1])**15*quartic**9
quot,left=divmod(g,expected)
assert left.is_zero() and quot.degree()==0
print('Linear-intercept same clock: exact resultant degrees 340,450,510 leave only the quartic scale.')


quartic=528*t**4-528*t**3+180*t*t-24*t+1
Hr=s.Poly(s.expand(z**3*hh.subs(w,1/z)),z).as_expr()
assert s.expand(Hr.subs(z,2)+320*t*quartic)==0
h1v=s.Poly(f1.subs(w,s.Rational(1,2)),x,t,domain=s.QQ).exquo(s.Poly(x-2,x,t,domain=s.QQ))
h2v=s.Poly(f2.subs(w,s.Rational(1,2)),x,t,domain=s.QQ).exquo(s.Poly(x-2,x,t,domain=s.QQ))
h3v=f3.subs(w,s.Rational(1,2))
rows=[s.Poly(s.resultant(quartic,f,t),x,domain=s.QQ) for f in (h1v.as_expr(),h2v.as_expr(),h3v)]
assert [g.degree() for g in rows]==[12,16,24]
assert rows[0].gcd(rows[1]).gcd(rows[2]).degree()==0
print('Linear-intercept same clock: forced harmonic root two; exact quartic specialization has constant gcd.')
