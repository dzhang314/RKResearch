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
def witness(a,b,s):
 F,m,r,v,_=data(a,b,s); row=[]
 for early in (True,False):
  for role,k in env['reps'](F,q,list(zip(r,v)),early):
   rr=[r[j] for j in role]; vv=[v[j] for j in role]
   z=env['evalrole'](F,p,m,rr,vv,early_only=early,cheap=False)
   if (z if early else all(z[1:])):row.append(role);break
  else:raise AssertionError((a,b,s,early))
 return row

ps=list(parameters())
assert len(ps)==171
coll=[r for r in ps if any(e!=1 for k,e in r[2])]
assert coll==[(2,1,((1,2),(2,1),(3,1)))]
u=E.gen();t=2+u
assert t*t+14*t+8==0
H1=x+9*u+6; H2=x*x+(2*u+11)*x+14
H3=x**3+(17*u+8)*x*x+4*u*x+4*u+13
assert S(J7)+t*S(J6)==13*H1**2*H2*H3
assert all((pow(x,q,g)-x).gcd(g).degree()==0 for g in (H2,H3))
for a,b,s in ps:witness(a,b,s)
print("Quadratic residues: 171 Frobenius orbits, 170 square-free hulls and one double-root hull.")
print("Full early-dead and all-live branch witnesses: 342.")
