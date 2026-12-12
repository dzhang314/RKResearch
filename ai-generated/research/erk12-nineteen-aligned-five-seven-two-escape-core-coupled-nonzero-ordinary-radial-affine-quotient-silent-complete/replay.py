from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import runpy
from flint import fmpz_poly as ZZ
base=Path(__file__).resolve().parent.parent
stem='erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient'
p1=base/(stem+'-silent-ten-exceptional-fields')
p2=base/(stem+'-silent-canceled-pole-fields')
for loc,h,rh in [
 (p1,'745e44bcd590b452dae2689321b559702bb85e3185a67c5b128f99d150055f28','339a4311ff511ddfc4eb7d3d11357b16971bef08735c849049dc768f94e0875d'),
 (p2,'9cc6a71062810c7ba9eb3be02801e78a4b10283ed6480f0de9f20b17fea5c9ca','b5f6dcdf3a61b23b809ca623582815373c58660720d2f000b27353f9b98ae135')]:
 assert sha256((loc/'SHA256SUMS').read_bytes()).hexdigest()==h
 assert sha256((loc/'replay.py').read_bytes()).hexdigest()==rh
with redirect_stdout(StringIO()):
 L=runpy.run_path(str(p1/'replay.py'))
l=L['L']; K=l['K']
factor,rp,mp=(L[z]for z in ('factor','rp','modprog'))
eq=l['eq']
E=l['E']
# The completed prior replay reused its global zero for finite-field polynomials.
E.__init__.__globals__['zero']=ZZ([])
h1=K['TT'](E(1))
h2=K['pi']-K['j']
for tag,h,p,t,h_roots,bad,gate in [
 ('192fce8a490a',h1,67,14,(10,12,54),10,'T(1)'),
 ('5ffca749504e',h2,47,36,(6,17,20),20,'pi-j')]:
 f=factor(tag); fr=rp(f,p)
 assert f.degree()==fr.degree()==23 and fr(t)==0 and fr.derivative()(t)!=0
 norm=h.norm()
 assert divmod(norm.a[0],f)[1]==0 and norm.d.gcd(f).degree()==0
 print('  exact norm',gate,'degree pair', (norm.a[0].degree(),norm.d.degree()), 'hashes',l['signature'](l['pp'](norm.a[0])),l['signature'](l['pp'](norm.d)))
 C=4752*t**5-5280*t**4+1800*t**3-240*t**2+1
 H=rp(ZZ([2,3-40*t,-2*C,-528*t**5]),p)
 assert H.degree()==3 and sorted((int(r),n)for r,n in H.roots())==[(r,1)for r in h_roots]
 data={}
 for r in h_roots:
  _, rec=mp(p,t,r)
  ev,poly=eq(t,r,p)
  hp=ev(h)
  assert (hp==0)==(r==bad)
  if r==bad:
   assert rec==('old square zero',False,False)
   Q,TT,D,N=(poly(K[z])for z in ('Q','TT','D','N'))
   assert D.degree()==1 and D.gcd(N).degree()==0
   if gate=='T(1)':
    assert TT(1)==0 and D(1)!=0 and TT!=Q
   else:
    assert TT==Q and D.gcd(Q).degree()==0
  else:
   assert rec==(2,5,5,0,0)
  data[r]=hp
 print(tag,'degree 23 at',(p,t),':',gate,'residues',data,'; exact bad r residue',bad)
print('both retained fields excluded by original nonharmonic geometry, four remaining components fail true tenth squares')
print('complete silent genuinely affine quotient exclusion; unrestricted ERK12 interval unchanged')
