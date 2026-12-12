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
 assert src.count(b'early_only=False,cheap=False):')==1
 src=src.replace(b'early_only=False,cheap=False):',b'early_only=False,cheap=False,remaining=()):')
 assert src.count(b'no=unit(F,p,m,[Q4,Q5,E0,E1])')==1
 src=src.replace(b'no=unit(F,p,m,[Q4,Q5,E0,E1])',b'ns=[Q4,Q5,E0,E1,*[elim(T,B,dm) for T,B in ((T0,B0),(T1,B1)) for dm in (ds0,ds1)]]\n no=unit(F,p,m,ns)')
 assert src.count(b' return early,True,no,mask')==1
 src=src.replace(b' return early,True,no,mask',b' if not no and remaining:no=sixth_replay(F,p,m,rs,v,R,Z,first,ff,mm,h,Hh,JP,T0,B0,Y,Me,ns,remaining)\n return early,True,no,mask')
 src+="\ndef sixth_replay(F,p,m,rs,v,R,Z,first,ff,mm,h,Hh,JP,T0,B0,Y,Me,ns,remaining):\n a,t,u,d,e=rs\n one,zero=F(1),F(0)\n prim=lambda p,x:sum(z*x**(k+1)/F(k+1) for k,z in enumerate(p.coeffs()))\n matrix=[[h,r*h,r*r*h,vv] for r,h,vv in zip(rs,Hh,v)]\n Delta=det(matrix)\n def cramer(vals):\n  return [det([r[:i]+[q]+r[i+1:] for r,q in zip(matrix,vals)]) for i in range(4)]\n c0,c1=map(cramer,JP)\n ev=lambda q,r:sum(z*r**i for i,z in enumerate(q[:3]))\n dev=lambda q,r:q[1]+2*q[2]*r\n a,b=c0[:3],c1[:3]\n comp=det([a+[0],[0]+a,b+[0],[0]+b])\n P=prod(R([-r,one]) for r in (zero,*rs));Q=prod(R([-r,one]) for r in (zero,*rs[:4]))\n CQ=cramer([prim(Q,r) for r in rs])\n vpol=Z*R(J6)\n u0=lambda x:unit(F,p,m,[*ns,x])\n for n,q in [('T0',T0),('Delta',Delta),('comp',comp)]:\n  if not u0(q):return n\n for r,matched in remaining:\n  D=ev(c1,r)-r*ev(c0,r)\n  if not u0(D):return ('D',matched)\n  vr=vpol(r);vp=vpol.derivative()(r)\n  V=Delta*(prim(Z*P,r)-r*prim(P,r))-vr*(c1[3]-r*c0[3])\n  M=dot(h,[f(r) for f in mm])-Y*dot(h,[(s-d)*f(r) for s,f in zip(first,ff)])\n  JM=dot(h,[prim(f,r) for f in mm])-Y*dot(h,[(s-d)*prim(f,r) for s,f in zip(first,ff)])\n  if not matched:\n   U=Delta*prim(P,r)*D-ev(c0,r)*V-vr*c0[3]*D\n   tau=(r-e)*(Delta*prim(Q,r)*D-ev(CQ,r)*V-vr*CQ[3]*D)-U\n   lhs=U*(M*D+V)*Q(e)*T0+tau*(Me*T0-B0)*D*Q(r)\n   rhs=Delta*D*P(r)*Q(e)*T0*(JM*D+Y*(r-d)*V)\n   if not u0(lhs-rhs):return 'finite'\n  else:\n   assert r in rs and P.derivative()(r)!=0\n   hr=T0*Hh[rs.index(r)] if r!=e else -B0\n   Dp=dev(c1,r)-r*dev(c0,r)-ev(c0,r)\n   Vp=-Delta*prim(P,r)-vp*(c1[3]-r*c0[3])+vr*c0[3]\n   dp=Vp*T0-hr*Dp\n   U=-(dev(c0,r)*hr*D+ev(c0,r)*dp+vp*c0[3]*D*T0)\n   Mp=dot(h,[f.derivative()(r) for f in mm])-Y*dot(h,[(s-d)*f.derivative()(r) for s,f in zip(first,ff)])\n   left=(Mp*D*T0+dp)*Q(e)-Q.derivative()(r)*(Me*T0-B0)*D\n   bw=Delta*Q(r)*D*T0-dev(CQ,r)*hr*D-ev(CQ,r)*dp-vp*CQ[3]*D*T0\n   bk=bw*(Me*T0-B0)-(M*D*T0+Y*hr*D+Y*(r-d)*dp)*Delta*Q(e)*T0\n   if not u0(U*left+P.derivative()(r)*D*bk):return 'coalescence'\n return True\n".encode()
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


F,m,rr,v,raw=data(2,1,((1,2),(2,1),(3,1)))
n1=n2=k1=k2=0
for early in (True,False):
 for role,n in env['reps'](F,q,list(zip(rr,v)),early):
  if not any(raw[i][1]==2 for i in role):continue
  rem=[(rr[i],True) for i in role if raw[i][1]==2]+[
       (rr[i],False) for i in range(len(rr)) if i not in role]
  assert len(rem)==2
  a=[rr[i] for i in role];b=[v[i] for i in role]
  z=env['evalrole'](F,p,m,a,b,early_only=early,cheap=False)
  if early:
   assert z
   n1+=n;k1+=1
  else:
   assert z[1] and z[3]
   if not z[2]:
    z=env['evalrole'](F,p,m,a,b,early_only=False,cheap=False,remaining=rem)
    assert z[1:]==(True,True,True),z
    n2+=n
   k2+=n
assert (n1,k2,n2)==(300,100,20)
print("Exactly one matched lift: 300 early-dead and 100 all-live first-five roles.")
print("Twenty regular no-completion roles required both possible sixth debuts.")
