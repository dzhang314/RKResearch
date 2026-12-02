"""Load the original physical six-site source and original rational checkers by their sibling path."""
from pathlib import Path
import importlib.util,sys,json,gzip
P=Path(__file__).resolve().parent
A=P.parent/'sdirk-nine-seven-edge-third-regular-fourth-pencil'
sys.path.insert(0,str(A))
sp=importlib.util.spec_from_file_location('s9originalfourth',A/'certify.py');o=importlib.util.module_from_spec(sp);sp.loader.exec_module(o)
from guard import D as d0,pp,mult,rem,mon
from codec import load
from quadratic import qclass
from schur import vect,schur
from flint import nmod_poly as NP,fmpq_poly as FP,fmpq as QQ
def base():
 v=json.loads(gzip.decompress((A/'pencil.json.gz').read_bytes()));a,m=o.initial();mod=list(map(o.rat,v['mod'][0]));return v,a,m,mod
def unpack(poly):
 if not poly:return []
 a=poly.to_dict();wm=poly.degrees()[1]
 return [FP([a.get((j,i),0)for j in range(8)])for i in range(wm+1)]
def fromH(h):return [[str(t)for t in a]for a in mon(unpack(h))]
def support(v,extra,order,profiles):
 groups={k:[z for row in M for z in row]for k,M in v.items()}
 for k,M in extra.items():
  if k in ('poles',):continue
  groups[k]=[z for row in M for t in row for z in t]if k in('fourth','t5','sinv')else[z for row in M for z in row]
 # The ancestor initial head has exactly these four original denominator atoms: d2, V*d2, 16*d2, L.
 a,m=o.initial();head=[next(iter(z.f))for z in (a[2][1],a[1][2],a[2][2],a[3][1])]
 ext=[fromH(o.atoms[j])for j in head]+[fromH(a[1][2].n)]
 groups['initial']=[[[],c]for c in ext];fs=list(map(pp,extra['poles']))
 seen={};actual=set();paid=set();t3=set()
 for j,(k,idx)in enumerate(order):
  f=groups[k][idx][1];key=tuple(map(tuple,f));assert key not in seen
  I=[(i,u[j])for i,u in enumerate(profiles)if u[j]];gg=[FP([1])]
  for i,e in I:
   for _ in range(e):gg=mult(gg,fs[i])
  assert pp(f)==gg;seen[key]={i for i,e in I}
 for k,vs in groups.items():
  for n,d in vs:
   if len(d)<=1:continue
   S=seen[tuple(map(tuple,d))]
   if k=='initial':paid|=S
   else:actual|=S
   if k=='t3':t3|=S
 assert sum(len(fs[i])-1 for i in actual)==107
 assert sum(len(fs[i])-1 for i in actual-paid)==97
 # Coprimeness of each actual nonconstant six-site denominator with its numerator over K:
 # monic denominator, coefficient-integral evaluation in this place, and gcd one of both reductions.
 p=1000723403;q=81841603
 def vp(y,p):return int(y.p)*pow(int(y.q),-1,p)%p
 def red(t):return NP([sum(vp(v,p)*pow(q,j,p)for j,v in enumerate(a))%p for a in t],p)
 assert NP(d0,p)(q)==0 and NP(d0,p).derivative()(q)!=0
 for n,d in groups['t3']:
  if len(d)==1:continue
  aa,bb=red(pp(n)),red(pp(d));assert bb.degree()==len(d)-1 and aa.gcd(bb).is_one()
 inds=sorted(actual-paid-t3);assert sum(len(fs[i])-1 for i in inds)==82
 return inds,fs
