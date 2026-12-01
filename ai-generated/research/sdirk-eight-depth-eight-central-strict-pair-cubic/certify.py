"""Twelve authorized original axis divisions reduce the paid central equations to two bicubics."""
from pathlib import Path
import json,sys,hashlib
from math import lcm
from flint import fmpq_mpoly_ctx as QQ,fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as NP
from functools import reduce
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-eight-central-twin-clocks-distinct'));import equations as eq
def sw(q):return q.context().from_dict({(i,k,j):a for(i,j,k),a in q.to_dict().items()})
def hashq(q):return hashlib.sha256(repr(sorted((k,int(v))for k,v in q.to_dict().items())).encode()).hexdigest()
def saturation(raw):
 T=QQ.get(('g','u','v'));g,u,v=T.gens();A=QQ.get(('g','u'));G,U=A.gens();M=T.from_dict(raw[0].to_dict());K=T.from_dict(raw[3].to_dict());log=[]
 def tr(z,c):return sum(a*G**i*U**j*c**k for(i,j,k),a in z.to_dict().items())
 def lift(h):return T.from_dict({(i,j,0):a for(i,j),a in h.to_dict().items()})
 for axis in (2,1):
  for c,n in [(0,3),(1,2),(2,1)]:
   z=tr(M,c)
   for step in range(n):
    quotient,r=divmod(tr(K,c),z);assert r.is_zero();out,r=divmod(K-lift(quotient)*M,v-c);assert r.is_zero()
    assert K==(v-c)*out+lift(quotient)*M;K=out
   log.append([axis,c,n,list(map(int,K.degrees()))])
  K=sw(K);M=sw(M)
 den=lcm(*(int(a.denominator)for a in K.to_dict().values()));K=eq.elim.prim(eq.Z.from_dict({k:int(v*den)for k,v in K.to_dict().items()}))
 assert sw(K)==K and K.degrees()==(17,3,3);return K,log
def run():
 h=eq.physical();M=h[0];K,log=saturation(h);first=eq.elim.inner(M,K);other=eq.elim.inner(sw(M),sw(K));assert first==other
 g,s=eq.A.gens();C,r=divmod(first,g**14);assert r.is_zero()and C.degrees()==(42,18)and eq.two0(C)==0 and C.factor()[1] in ([(C,1)],[(-C,1)])
 print('complete twelve original monic divided differences by v then u: 0^3,1^2,2^1 on each axis; strict symmetric companion has degrees (17,3,3)')
 print('both full ordered eliminants of the two bicubics equal g^14 times one irreducible C of bidegree (42,18)')
 cd=C.to_dict();zs=[Z([cd.get((i,j),0)for i in range(43)])for j in range(19)];assert reduce(lambda a,b:a.gcd(b),zs).is_one()
 X=Z([0,1]);a=sum((3**j*z for j,z in enumerate(zs)),Z([]));b=sum((4**j*z for j,z in enumerate(zs)),Z([]));a=a//a.content();b=b//b.content();assert a.degree()==b.degree()==42 and a.gcd(b).is_one()
 print('19 literal C-coefficients have gcd 1 in Q[g]; test sections u=3,4 retain exact degree 42 and primitive gcd 1')
 data={'K':hashq(K),'C':hashq(C),'coefficients':[[int(i),int(j),int(a)]for(i,j),a in sorted(C.to_dict().items())],'divisions':log,'units':[]}
 for p in (1009,1013):
  aa,bb=[NP(list(map(int,q)),p)for q in (a,b)];assert aa.degree()==bb.degree()==42 and aa.gcd(bb).is_one();data['units'].append([p,list(map(int,aa)),list(map(int,bb))]);print('full-degree section coprimality control',p)
 f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(f.read_text())
if __name__=='__main__':run()
