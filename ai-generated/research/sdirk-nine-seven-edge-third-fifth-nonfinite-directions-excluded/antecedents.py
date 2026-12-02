from pathlib import Path
import sys
R=Path(__file__).resolve().parents[1];PP=R/'sdirk-nine-seven-edge-third-fifth-projective-pivots-excluded';FF=R/'sdirk-nine-seven-edge-third-fifth-required-pole';sys.path.insert(0,str(PP));sys.path.insert(0,str(FF))
from places import run as paired
from literal import run as literal
from receipt import material
import field as ac
from bridge import rem,pp
from flint import nmod_poly as NP
def mod(f,p,q):
 return NP([sum(int(a.p)*pow(int(a.q),-1,p)*pow(q,j,p)for j,a in enumerate(t))%p for t in f],p)
def start():
 extra=ac.setup();v,pa,mu,(s,t)=ac.base();sg,pg=ac.cv(s),ac.cv(t);Z=ac.qclass((sg,pg),ac.X)
 bs=[[ac.cv(ac.o.rat(x))for x in row]for row in v['pencil']]+[[ac.X(1),ac.X(0)],[ac.X(0),ac.X(1)]]
 ps=[Z(y,x)for x,y in bs];groups=[tuple(ac.cv(z)for z in g)for g in pa]
 return v,sg,pg,Z,ps,groups
def check(v,sg,pg,ix,L,must_vanish=(),extra_units=()):
 f=ac.ws[ix]
 val=L.norm();_,rr=rem(ac.unpack(val.n),f);assert not rr
 # Evaluation on L=0 is x+y*tau at tau=-L.a/L.b, cleared by the live L.b.
 for w in must_vanish:
  z=L.b*w.a-L.a*w.b;_,rr=rem(ac.unpack(z.n),f);assert not rr
 guards=[L.b,sg**2-4*pg]+[w.a*L.b-w.b*L.a for w in extra_units]
 for p,q in ((65537,3669),(786433,744278)):
  m=mod(f,p,q);assert m.degree()==len(f)-1 and m.leading_coefficient()==1
  # All parent comparison denominator polynomials (including the selected inverse and reciprocal Klein leading) are units on the full class.
  for mat in v.values():
   for line in mat:
    for n,d in line:assert m.gcd(mod(pp(d),p,q)).is_one()
  for g in guards:
   assert m.gcd(mod(ac.unpack(g.n),p,q)).is_one()
  # Every unreduced intermediate is built from head data and the paid parent fractions by addition and multiplication.
  for h in (val,L.a,L.b,*guards,*[w.a for w in must_vanish],*[w.b for w in must_vanish]):
   for j,e in h.f:assert m.gcd(mod(ac.ws[j],p,q)).is_one()
 return len(f)-1
