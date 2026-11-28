#!/usr/bin/env python3
"""Check deliberate rational split sections W_f(z(c))=0 for elliptic/cancellation intersections."""
import os,sys
from importlib.util import spec_from_file_location,module_from_spec
s=spec_from_file_location('qs',sys.argv[3])
qs=module_from_spec(s);s.loader.exec_module(qs)
from sympy import QQ,Poly,Symbol
from sympy.polys.fields import field
from fractions import Fraction as F
from inverse_chart import outer_pencil,val,setup,linear_head,delta
K,c=field('c',QQ)
lines=[('0',K(0)),('1',K(1)),('c',c),('1-c',1-c),('c/(1+c)',c/(1+c)),
       ('2c/3',2*c/3),('c/2',c/2),('1/2',K(F(1,2))),('2c',2*c)]
_,W0=outer_pencil(c,K(0));_,W1=outer_pencil(c,K(1))
for label,z in lines:
  if len(sys.argv)>5 and label not in sys.argv[5:]:continue
  u,v=val(W0,z), val(W1,z)
  if u==v:
    print('W-fiber collapsed',label,flush=True)
    continue
  f=u/(u-v); U,W,R,L=qs.Kc(c,f)
  assert not val(W,z)
  wsplit=2*W[2]*z+W[1]
  if not (W[2] and wsplit):
    print('W-fiber unsplit quadratic',label,flush=True)
    continue
  D=qs.get_lam(U,W)
  assert D[4]==W[2]**2*wsplit**2
  E,F1,F2,F3,F4=D
  S=4*F4*F2-F3*F3
  chord=(S*S-64*F4**3*E)/(8*F4*(8*F4*F4*F1-F3*S))
  sections=[(2,chord,None)]
  if int(sys.argv[4])>=3:
   Q,P=qs.normalize(D)
   sections=list(qs.successive(Q,P,int(sys.argv[4])))
   assert sections[0][0]==2 and sections[0][1]==chord
  print('line',label,'f degree',f.numer.degrees(),f.denom.degrees(),flush=True)
  for i,la,_ in sections:
    H=la-L
    print('  i',i,'degrees',H.numer.degrees(),H.denom.degrees(),flush=True)
    N=Poly(H.numer.as_expr(),Symbol('c'))
    roots=N.ground_roots()
    print('  rational roots',roots,flush=True)
    for cc in roots:
      if cc in (0,1):
       print("  excluded c",cc,flush=True)
       continue
      den=H.denom.evaluate(c.numer,cc)
      parts=[den,f.denom.evaluate(c.numer,cc),la.denom.evaluate(c.numer,cc),L.denom.evaluate(c.numer,cc)]
      if not all(parts):
       print('  exceptional factor (difference,F,lambda_m,lambda_star denominators)',cc,list(map(bool,parts)),flush=True)
       if not parts[1]:assert f.numer.evaluate(c.numer,cc)
       continue
      f0=f.numer.evaluate(c.numer,cc)/parts[1]
      print("  prospective (c,f)",cc,f0,flush=True)
