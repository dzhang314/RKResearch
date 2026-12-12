#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from itertools import product
from math import lcm
import runpy,sys
def load_engine(roots,direct):
 def path(stem,file):
  label="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"+stem
  return next(r/label/file for r in roots if (r/label/file).is_file())
 apply=runpy.run_path(str(path('finite-parameter-spectrum','replay.py')))['apply_extension']
 src=apply(path('projective-seventeen','replay.py').read_bytes(),path('rational-reducibility','all-roles.diff').read_bytes())
 hashes=runpy.run_path(str(path('projective-nineteen-complete','replay.py')))['HASHES']['ordinary.diff']
 assert sha256(src).hexdigest()==hashes[0]
 src=apply(src,path('projective-nineteen-complete','ordinary.diff').read_bytes())
 assert sha256(src).hexdigest()==hashes[1]
 assert src.count(b'\nfor t in range(20):')==1
 src=src[:src.rindex(b'\nfor t in range(20):')]
 assert src.count("JP=[[prim(probe,r) for r in rs] for probe in (P,Z*P)]".encode())==1
 src=src.replace("JP=[[prim(probe,r) for r in rs] for probe in (P,Z*P)]".encode(),"JP=[[prim(probe,r) for r in rs] for probe in (P,Z*P)]\n if 'critical_column' in globals():JP[1]=[critical_column[r] for r in rs]".encode())
 src=src.replace(b'no=unit(F,p,m,[Q4,Q5,E0,E1])',b'no=unit(F,p,m,[Q4,Q5,E0,E1,*[elim(T,B,dm) for T,B in ((T0,B0),(T1,B1)) for dm in (ds0,ds1)]])')
 env={'__name__':'degree_two_test'}
 exec(compile(src,'p19-ordinary','exec'),env)
 env['DIRECT']=direct
 return env
assert sys.argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
env=load_engine(roots,sys.argv[1:]==["direct"])
C,Rc=env['fq_default_ctx'],env['fq_default_poly_ctx']
J6,J7=env['J6'],env['J7']
p=19;q=p*p
from flint import fmpz_mod_poly_ctx
E=C(modulus=fmpz_mod_poly_ctx(p)([2,18,1]),var='u',fq_type='FQ_NMOD'); S=Rc(E)
U=S([2,18,1]);assert S(E.modulus().coeffs())==U
x=S.gen()
def parameters():
 for a,b in product(range(p),range(1,p)):
  t=E([a,b])
  if tuple(t.to_list())>tuple((t**p).to_list()):continue
  W=S(J7)+t*S(J6)
  lc,fs=W.factor()
  assert W==lc*env['prod'](g**m for g,m in fs) and W.degree()==7 and W[0]!=0
  shape=tuple(sorted((g.degree(),m) for g,m in fs))
  yield a,b,shape
def data(a,b,s):
 m=2*lcm(*(k for k,e in s))
 F=C(p,m,'z',fq_type='FQ_NMOD'); R=Rc(F)
 us=R([2,18,1]).roots()
 assert len(us)==2 and all(k==1 for _,k in us)
 u=min((r for r,_ in us),key=lambda r:tuple(r.to_list()))
 t=a+b*u
 W=R(J7)+t*R(J6)
 raw=sorted(W.roots(),key=lambda re:tuple(re[0].to_list()))
 assert len(raw)==sum(k for k,e in s)
 assert sum(j for _,j in raw)==7 and W==W[7]*env['prod']((R.gen()-r)**j for r,j in raw)
 r=[r for r,j in raw]
 v=[r*R(J6)(r) for r in r]
 assert all(r) and all(v)
 return F,m,r,v,raw


def exact_critical_rank(direct):
 import sympy as S
 from sympy.polys.domains import QQ
 from sympy.polys.agca.extensions import MonogenicFiniteExtension
 x,t=S.symbols("x t")
 f=sum(v*x**i for i,v in enumerate(J6))
 g=sum(v*x**i for i,v in enumerate(J7))
 dc=S.Poly((S.diff(g,x)*f-g*S.diff(f,x)).subs(x,t),t,domain=QQ).monic()
 assert dc.degree()==12 and [(z.monic(),k) for z,k in dc.factor_list()[1]]==[(dc,1)]
 K=MonogenicFiniteExtension(dc)
 P=lambda z:S.Poly(z,x,domain=K)
 th=-K(S.Poly(g,x).eval(t))/K(S.Poly(f,x).eval(t))
 W=(P(g)+P(f).mul_ground(th)).mul_ground(K(1)/K(J7[-1]))
 U,rem=W.div(P((x-t)**2))
 assert rem.is_zero and U.degree()==5 and U.LC()==1
 Z=P(x)*U
 C0=Z.integrate().rem(U)
 C1=(P(x)*Z).integrate().rem(U)
 V=(P(x)*P(f)).rem(U)
 rows=[tuple(K(c.nth(i)) for c in (C0,C1,V)) for i in range(5)]
 def minor(i,j):
  a,b,c=rows[i]; x,y,z=rows[j]
  return a*z-c*x
 i,j=next((i,j) for i,j in env['combinations'](range(5),2) if minor(i,j))
 a,b,c=rows[i]; x0,y,z=rows[j]
 A=(b*z-c*y)/minor(i,j);B=(a*y-b*x0)/minor(i,j)
 if direct:
  for i,j,k in env['combinations'](range(5),3):
   a,b,c=rows[i];xx,y,z=rows[j];r,s,t0=rows[k]
   assert not (a*(y*t0-z*s)-b*(xx*t0-z*r)+c*(xx*s-y*r))
 else:
  assert all(b==A*a+B*c for a,b,c in rows)
 L=(P(x)*Z).integrate()-Z.integrate().mul_ground(A)-(P(x)*P(f)).mul_ground(B)
 quo,rem=L.div(U)
 assert quo.degree()==3 and rem.is_zero and L==quo*U
exact_critical_rank(env['DIRECT'])

from collections import Counter
F,m,rr,v,raw=data(2,1,((1,2),(2,1),(3,1)))
R=Rc(F);X=R.gen();s=next(r for r,k in raw if k==2)
ordinary=[r for r,k in raw if k==1];one=F(1); zero=F(0)
prod=env['prod'];prim=lambda z,r:sum(c*r**(i+1)/F(i+1) for i,c in enumerate(z.coeffs()))
U=prod(X-r for r in ordinary)
Q=(X-s)**2
j6,j7=R(J6),R(J7);th=-j7(s)/j6(s)
W=j7+th*j6
assert W[7]!=0 and W==W[7]*Q*U and U(s)!=0
crit=j7.derivative()*j6-j7*j6.derivative()
assert crit(s)==0 and crit.derivative()(s)!=0 and j6(s)!=0
j0=[prim(X*U,r) for r in ordinary];j1=[prim(X*X*U,r) for r in ordinary]
v=[r*j6(r) for r in ordinary]
i,j=next((i,j) for i,j in env['combinations'](range(5),2) if j0[i]*v[j]-j0[j]*v[i]!=0)
det0=j0[i]*v[j]-j0[j]*v[i]
C=(j1[i]*v[j]-j1[j]*v[i])/det0
K=(j0[i]*j1[j]-j0[j]*j1[i])/det0
assert all(z==C*y+K*w for z,y,w in zip(j1,j0,v))
U1=(j6*Q.inverse_mod(U)/W[7])%U
vp=(X*j6).derivative();Wp=W.derivative()
assert all(Wp(r)!=0 and j6(r)!=0 for r in ordinary)
rows={r:prim((X-C)*X*U1,r)+K*vp(r)*j6(r)/Wp(r) for r in ordinary}
env['critical_column']=rows
counts=Counter()
for early in (True,False):
 for role,n in env['reps'](F,q,list(zip(ordinary,v)),early):
  z=env['evalrole'](F,p,m,[ordinary[i] for i in role],[v[i] for i in role],early_only=early,cheap=False)
  counts[early,z if early else z[1:]]+=n
  assert z if early else all(z[1:]),(early,role,z)
assert counts=={(True,True):60,(False,(True,True,True)):20}
print("Exact critical-field rank-two identity and simple critical lift guards verified.")
print("Both omitted lifts: revised fifth bank excludes 60 early-dead and 20 all-live roles.")
