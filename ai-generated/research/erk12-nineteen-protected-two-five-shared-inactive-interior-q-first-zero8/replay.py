
import sympy as s, flint
from functools import reduce
from math import gcd
z,t,X=s.symbols('z t X')
D=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
P=3*z*z-15*z+20
Q=-2*(3*z*z-9*z+4)*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
B=X**5/5-(z+3)*X**4/4+(3*z+2)*X**3/3-z*X**2
S0=z*z*P*(z-2)
ll=8*D(z*t)-z*z*P*D(2*t)
l0=S0*D(2*t)-2*ll
S=2*S0*D(t*X)+15*s.cancel(B/X)*(l0+X*ll)
sq,rr=s.div(S,(X-2)*(X-z),X)
assert s.expand(rr)==0
pr=s.Poly(sq,X).prem(s.Poly(Q,X))
ff=[]
for k in (0,1):
 p=s.Poly(pr.nth(k),z,t).clear_denoms(convert=True)[1].primitive()[1]
 assert p.degree_list()==(11,5)
 ff.append(p.as_expr())
ctx=flint.fmpz_mpoly_ctx.get(('z','t'),'lex')
def fp(f):
 return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,t).terms()})
def pri(f):
 if f.is_zero():return f
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return ctx.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
g= [fp(a) for a in ff]
l0, ll, T = map(fp,(l0,ll,t))
H=pri(sum((dj*(-T*l0)**j*ll**(5-j) for j,dj in enumerate([-1,20,-120,300,-330,132])),ctx.constant(0)))

assert H.degrees()==(25,30)
G=pri(g[0].resultant(g[1],'t'))
R=pri(g[0].resultant(H,'t'))
assert G.degrees()==(95,0) and R.degrees()==(450,0)
d=pri(G.gcd(R))
guard=fp(z**15*(z-2)**10*P**10)
assert d in (guard,-guard)
print("exact degrees 95 and 450; common factor has only forbidden z,P,z-2")
