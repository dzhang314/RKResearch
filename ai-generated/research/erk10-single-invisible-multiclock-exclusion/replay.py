"""A degree-preserving place of the previous exact field and two quartics."""
from pathlib import Path
import runpy
from functools import reduce
import sympy as Z
old=runpy.run_path(str(Path(__file__).resolve().parent.parent /
    'erk10-single-invisible-three-pair-field' / 'replay.py'))
M=103; p0,q0=55,100
pvar,qvar=(old[n] for n in ('p','q'))
at={pvar:p0,qvar:q0}
def mod(a):
 n,d=Z.fraction(Z.cancel(a))
 assert int(d)%M!=0
 return int(n)*pow(int(d),-1,M)%M
P=Z.Poly(old['P57'],pvar)
tri=Z.Poly(old['K57'],qvar)
assert mod(P.LC())==50 and mod(P.eval(p0))==0
assert all(int(z.q)%M!=0 for z in Z.Poly(tri.as_expr(),qvar,pvar).coeffs())
assert mod(tri.LC().subs(at))==56 and mod(tri.as_expr().subs(at))==0
assert [mod(old[n].subs(at)) for n in ['N','D']]==[72,57]
vv=Z.symbols('v'); K=Z.GF(M).frac_field(vv); v=K.gens[0]; k=K.convert
one,zero=k(1),k(0)
p,q,w=k(p0),k(q0),k(72*pow(57,-1,M)%M)
g0,g1,g2=map(k,[mod(z.subs(at)) for z in old['cr']])
assert [g0,g1,g2]==list(map(k,[33,58,95])) and w==k(88)
t=p/2;c=1-q
G=lambda x:g0+x*(g1+x*g2)
A,B,C=G(one),-g1-2*g2,g2
assert A!=0 and C!=0
kappa=(2*B+c*C)/(2*A)
s=c/2-kappa*v
F=A-C*v;D=3*c*c-4*c*s+6*v
gq=-c**2*F*(2*kappa*c+4)/(2*D)
def plus(f,h):
 f=list(f)+[zero]*max(0,len(h)-len(f))
 for i,z in enumerate(h):f[i]+=z
 return f
def times(f,h):
 m=[zero]*(len(f)+len(h)-1)
 for i,z in enumerate(f):
  for j,k in enumerate(h):m[i+j]+=z*k
 return m
def neg(f):return [-z for z in f]
def scale(z,f):return [z*k for k in f]
def ev(f,x):return reduce(lambda s,z:s*x+z,reversed(f),zero)
def divrem(f,h):
 f=list(f);q=[zero]*(max(len(f)-len(h)+1,0))
 for i in range(len(q)-1,-1,-1):
  z=f[i+len(h)-1]/h[-1];q[i]=z
  for j,t in enumerate(h):f[i+j]-=z*t
 return q,f[:len(h)-1]
def rem(f,h):return divrem(f,h)[1]
def det(f,h):return f[0]*h[1]-h[0]*f[1]
def sub(f):return reduce(lambda s,z:plus(times(s,[one,-one]),[z]),reversed(f),[zero])
def div_t(f):
 q,r=divrem(f,[1-t,-one]); assert all(z==0 for z in r);return q
def pol(z):
 n,d=[Z.Poly(h.as_expr(),vv,modulus=M) for h in (z.numer,z.denom)]
 assert d.degree()==0
 return n*pow(int(d.as_expr()),-1,M)
T=[v,-s,one]; Gh=[A,B,C]; L=[one,kappa]; U=[zero,zero,-c,one]
Ub=rem(U,Gh); lb=rem(L,Gh); ly=rem([zero]+L,Gh)
assert det(Ub,lb)!=0
d=det(Ub,ly)/det(Ub,lb)
assert d*k(31)-k(27)==0
H4=list(map(k,[1,-14,56,-84,42])); H=lambda x:x*ev(H4,x)
knots=[t,p,w,q]
rs=[t*G(t), -4*t*G(t), -G(t)*w*w*(w-p)/(t*t), q*gq]
S0=[zero]*4; S1=[zero]*4
for i,(x,r) in enumerate(zip(knots,rs)):
 l=[one];den=one
 for j,n in enumerate(knots):
  if i!=j:l=times(l,[-n,one]);den*=x-n
 S0=plus(S0,scale(r/den,l));S1=plus(S1,scale(-(1-x)*H(x)/(r*den),l))
gg=[g0,g1,g2]
e0=sub(plus([zero]+times(gg,gg),neg(times(gg,S0))))
e1=sub(plus(neg(times(gg,S1)),neg(times([one,-one],H4))))
E=[scale(D,div_t(e0)),scale(F,div_t(e1))]
R=[]
for e in E:
 h=rem(e,T)
 R.append([h[0]/F,h[1]/F,ev(e,d)])
assert [[pol(z).degree() for z in r] for r in R]==[[3,3,1],[3,3,1]]
f,g=[pol(R[0][i]*R[1][2]-R[0][2]*R[1][i]) for i in [0,1]]
assert f.all_coeffs()==[4,45,-37,46,23]
assert g.all_coeffs()==[-9,27,30,-32,41]
assert f.resultant(g)==51 and f.gcd(g).is_one
print('Exact degree-preserving quartics at the 103-place:', f, g)
print('Sylvester resultant 51 modulo 103; no algebraic contact survives.')
