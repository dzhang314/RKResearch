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

 def change(a,b):
  nonlocal src
  a,b=a.encode(),b.encode()
  assert src.count(a)==1,a
  src=src.replace(a,b)
 change("ps=G*R([-ell[2],zero,ell[0]])",'''ps=G*R([-ell[2],zero,ell[0]])
 pivot=0
 if ell[0]==0:
  if ell[1]!=0:
   pivot=1
   ps=G*R([zero,-ell[2],ell[1]])
  else:
   pivot=2
   assert ell[2]!=0
   ph=G*R([ell[2],zero,-ell[0]])
   ps=G*R([zero,ell[2],-ell[1]])
 if early_only and pivot:guards.append(('dead-cut-pivot',pivot))''')
 change("ER.degree()!=3 or F0==0 or ell[0]==0", "ER.degree()!=3 or F0==0")
 change(" if early_only:\n  if early:return True", " if early_only:\n  if early:return True\n  guards.append(('early-extra-fifth',0))")
 change(" if not poleok:\n  H=-dot(pole,pc)", " if not poleok:\n  guards.append(('fourth-pole',0))\n  H=-dot(pole,pc)")
 change(" if not singok:\n  f0=dot(sing,f);j0=dot(sing,j)", " if not singok:\n  guards.append(('fourth-singular',0))\n  f0=dot(sing,f);j0=dot(sing,j)")
 change(" no=unit(F,p,m,[Q4,Q5,E0,E1])",''' ns=[Q4,Q5,E0,E1,*[elim(T,B,dm) for T,B in ((T0,B0),(T1,B1)) for dm in (ds0,ds1)]]
 no=unit(F,p,m,ns)
 def mixed():
  out=[]
  for exc in range(4):
   vals=[]
   for eta in (zero,one):
    H5=Hh+[eta]
    M=[[h,r*h,r*r*h,w,j0,j1] for r,h,w,j0,j1 in zip(rs,H5,v,*JP)]
    vals.append(det([row[:exc]+row[exc+1:] for row in M]))
   B,T=vals[0],vals[1]-vals[0]
   out.extend((T0*B-B0*T,T1*B-B1*T))
  return out
 if not no:
  guards.append(('mixed-uncompleted',0))
  no=unit(F,p,m,[*ns,*mixed()])''')
 change(" return early,True,no,mask",''' if not mask:
  guards.append(('mixed-completed',0))
  mask=unit(F,p,m,[Q4,Q5,*s0,*mask_eqs(T1,B1,E1),*mixed()])
 return early,True,no,mask''')
 env={'__name__':'degree_two_test','guards':[]}
 exec(compile(src,'p19-ordinary','exec'),env)
 env['DIRECT']=direct
 return env
assert sys.argv[1:] in ([],["direct"]) or sys.argv[1:2]==["slice"] or sys.argv[1:3]==["direct","slice"]
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
env=load_engine(roots,'direct' in sys.argv)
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

from collections import Counter
ps=[(a,b,s) for a,b,s in parameters() if all(e==1 for k,e in s)]
assert len(ps)==170
lo,hi=0,170
if 'slice' in sys.argv:
 j=sys.argv.index('slice');lo,hi=map(int,sys.argv[j+1:j+3])
assert 0<=lo<=hi<=170
total=[0,0]; counts={}
for ix,(a,b,s) in enumerate(ps[lo:hi],lo):
 F,m,r,v,_=data(a,b,s); per=[0,0]; local=Counter()
 for early in (True,False):
  for role,n in env['reps'](F,q,list(zip(r,v)),early):
   env['guards'].clear()
   z=env['evalrole'](F,p,m,[r[i] for i in role],[v[i] for i in role],early_only=early,cheap=False)
   assert (z is True if early else z[1:]==(True,True,True)),(ix,a,b,early,role,n,z)
   per[int(not early)]+=n
   for name,value in env['guards']:
    local[name+(' '+str(value) if value else '')]+=n
 assert per==[1260,420]
 total=[x+y for x,y in zip(total,per)]
 if local:counts[a,b]=dict(sorted(local.items()))
 if (ix+1)%5==0:print(f"Roles through parameter index {ix+1} checked.",flush=True)
for (a,b),items in counts.items():
 print(f"Residue {a}+{b}u: "+", ".join(f"{k}: {v}" for k,v in items.items()))
print(f"Square-free quadratic residues [{lo},{hi}): {total[0]} early-dead and {total[1]} all-live roles checked.")
