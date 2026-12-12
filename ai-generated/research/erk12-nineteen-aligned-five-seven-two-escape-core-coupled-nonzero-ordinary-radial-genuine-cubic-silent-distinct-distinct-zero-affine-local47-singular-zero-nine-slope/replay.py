from pathlib import Path
from flint import fmpz_poly
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc","1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-evaluated-leader-drop-old-clock-map","0c17bb31daf13386606ec29b7f5f245ce833009ebfd4f25a17c09356ebe0fb5b"]]
for name,sum0 in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==sum0
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='1db0aeaa4f234b382e7166268b24601aa20a5f1510e1da68c9a7c7b05524d660'
ns={'__file__':str(f)}
exec(compile(f.read_text().split('from flint import fmpq_poly,fmpz_poly',1)[0],str(f),'exec'),ns)
F,Ms=ns['F'],ns['Ms']
to=lambda a,k=0:fmpz_poly([a.get((k,j),0)for j in range(40)])
F0=to(F)
factors=F0.factor()[1]
print('exact F(0,r) factorization',[(h.degree(),e,str(h))for h,e in factors])
G=F0
for a in Ms:G=G.gcd(to(a))
print('exact all-axis common factorization',[(h.degree(),e,str(h))for h,e in G.factor()[1]])


from math import comb
from flint import fmpz_mod_poly_ctx
p=47;mod=fmpz_mod_poly_ctx(p);Z=mod.gen()
def Taylor(g,i,j,r):
 return sum(int(c)*comb(k,i)*comb(l,j)*(r**int(l-j))for (k,l),c in g.items()if k==i and l>=j)
# exact centre r=-2/5; no mixing with t=0, r=2.
from fractions import Fraction
r=Fraction(-2,5)
def rf(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
assert Taylor(F,0,0,r)==0 and all(Taylor(g,0,0,r)==0 for g in Ms)
fjet=[Taylor(F,1,0,r),Taylor(F,0,1,r)]
assert fjet==[0,0]
print('r9 exact two F first coefficients',fjet,flush=True)
print('r9 residue t- and s-matrix entries',[[rf(Taylor(g,i,j,r))for g in Ms]for i,j in ((1,0),(0,1))],flush=True)
AA=[mod(rf(Taylor(g,1,0,r)))+Z*rf(Taylor(g,0,1,r)) for g in Ms]
vv=[rf(Taylor(g,0,1,r))for g in Ms]
gg=mod(0)
for d in ns['mins'](ns['reshape'](AA),3):gg=gg.gcd(d)
print('singular r=9 first exact F derivatives zero:',[d==0 for d in fjet])
print('singular r=9 finite first-M-pencil gcd, vertical minors',gg,[d%p for d in ns['mins'](ns['reshape'](vv),3)])

f2=mod(rf(Taylor(F,2,0,r)))+Z*rf(Taylor(F,1,1,r))+Z**2*rf(Taylor(F,0,2,r))
assert gg==Z**3+37*Z**2+2*Z+3 and f2==31*Z**2+31*Z+17 and gg.gcd(f2)==Z+28
assert [d%p for d in ns['mins'](ns['reshape'](vv),3)]==[11,43,11,43]
print('singular r=9 F quadratic tangent',f2,'gcd with rank pencil',gg.gcd(f2),flush=True)
from flint import fmpq_poly, fmpq, fmpz_poly
from math import lcm
def qq(u):
 return fmpq(u.numerator,u.denominator)
def head(g,n,o):
 return [fmpq_poly([qq(Taylor(g,k+o-j,j,r)) for j in range(k+o+1)])for k in range(n+1)]
FF=head(F,6,2);MM=[head(g,6,1)for g in Ms]
z=fmpq_poly([0,1]);zero=fmpq_poly()
h0=FF[0]
print('exact F2 factors',h0.factor())
h1=[h for h,e in h0.factor()[1]if rf(Fraction(str(h(19))))==0]
assert len(h1)==1
h=h1[0]
assert h==33*z-16
co=h.coeffs();den=lcm(*[int(c.denominator)for c in co])
H=fmpz_poly([int(c.numerator)*(den//int(c.denominator))for c in co])
assert rf(Fraction(str(h.derivative()(19))))!=0 and int(H.derivative()(19))%47!=0
G0=ns['mins'](ns['reshape']([p[0]%h for p in MM]),3)
print('chosen exact factor',H,'exact all first M maximal minors zero:',[g%h==0 for g in G0],flush=True)
assert all(g%h==0 for g in G0)
def red(e):
 vals=e.coeffs()
 if not vals:return 0
 den=lcm(*[int(c.denominator)for c in vals]);d=den;k=0
 while d%p==0:d//=p;k+=1
 rr=19;pk=p;dd=int(H.derivative()(rr))%p
 for j0 in range(k):
    a=int(H(rr));assert a%pk==0
    rr+=(-a//pk*pow(dd,-1,p)%p)*pk
    pk*=p
 n=sum(int(c.numerator)*(den//int(c.denominator))*pow(rr,i,pk)for i,c in enumerate(vals))%pk
 assert n%(pk//p)==0
 return n//(pk//p)*pow(d,-1,p)%p
def mul(a,b,k):
 c=[zero]*(k+1)
 for i,v in enumerate(a[:k+1]):
    if v==0:continue
    for j,w in enumerate(b[:k+1-i]):
       if w!=0:c[i+j]=(c[i+j]+v*w)%h
 return c
def ev(f,zz,k):
 mx=max(g.degree()for g in f)
 powers=[[fmpq_poly(1)]+[zero]*k]
 for i in range(mx):powers.append(mul(powers[-1],zz,k))
 c=[zero]*(k+1)
 for i,g in enumerate(f[:k+1]):
    for j,w in enumerate(g.coeffs()):
       for a,b in enumerate(powers[j][:k+1-i]):
          c[i+a]+=w*b
 return [d%h for d in c]
D,iv,_=h0.derivative().xgcd(h)
assert D.degree()==0 and red(h0.derivative()%h)!=0
iv=iv/D[0];Z0=[z%h]
for k in range(1,7):
 Z0.append((-ev(FF,Z0,k)[k]*iv)%h)
 assert ev(FF,Z0,k)==[zero]*(k+1)
 arr=ns['reshape']([ev(m,Z0,k)for m in MM])
 from itertools import combinations,permutations
 nm=[]
 for idx in combinations(range(4),3):
    cc=[zero]*(k+1)
    for jj in permutations(range(3)):
       vals=[arr[i][j]for i,j in zip(idx,jj)]
       v=mul(mul(vals[0],vals[1],k),vals[2],k)
       e=sum(a>b for i,a in enumerate(jj)for b in jj[i+1:])%2
       cc=[(c-b if e else c+b)%h for c,b in zip(cc,v)]
    nm.append(cc)
 print('exact minor layer',k,[m[k]==0 for m in nm],[red(m[k]) for m in nm],'r-slope-series',[red(c)for c in Z0],flush=True)
 assert all(m==[zero]*(k+1)for m in nm)
assert [red(c)for c in Z0]==[19,15,30,38,13,36,31]

import sympy as s
t=s.symbols('t')
r=-s.Rational(2,5)+s.Rational(16,33)*t
q=lambda x:s.cancel(x)
d5=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
A=d5(2*t); B=d5(t)
h1=3-40*t
h2=-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
h3=-528*t**5
H=lambda X:2+h1*X+h2*X**2+h3*X**3
f=lambda X:X**2*(2-X)
k=q(H(r)/(3*A*f(r)))
a3=q(h3+3*A*k)
a=q(4*a3/A)
e=q(-(h2-6*A*k+r*a3)/a3)
j=q(-2/(r*a3))
xi=q((e-2)/j);gam=q(20-8*e+3*j)
D1=-3+12*k
D2=q(-6+(16*B-5*A)/A+12*k)
zz=q(-(D2/a+gam*(xi*r-1)/4)/(r*(1-2*xi)))
bt=q(gam/4-2*zz)
pi=q(r*bt/(D1/a-zz))
bar=lambda v:int(v.p)*pow(int(v.q),-1,47)%47
J=q((4-2*e+j)/t).subs(t,0)
j0=j.subs(t,0);P0=pi.subs(t,0)
Z=-(P0*J)/(j0*(2-P0/2))
X=2+Z*t
hh=q(zz+bt/X)
assert hh.subs(t,0)==0
hht=q(hh/t).subs(t,0)

diag=[Z,hht,J,J/hht]
assert diag==[s.Rational(-20,33),s.Rational(215,33),s.Rational(-80,3),s.Rational(-176,43)]
assert list(map(bar,diag))==[35,35,36,44]
assert bar(s.Rational(5,4)*Z*J/hht)==45
assert all(pow(i,2,47)!=11 for i in range(47))
print('actual old near-2 late slope, h/t, Q(2)/t, V, W, rebate/t:',35,35,36,44,31,45)
print('physical necessary narrowing; neither full disc nor physical tableaux asserted')
