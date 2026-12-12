from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
past=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
assert sha256((past.parent/'SHA256SUMS').read_bytes()).hexdigest()=='119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2'
assert sha256(past.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
blocks=past.read_text().split('\nfrom pathlib import Path')
assert len(blocks)==2
exec(compile(blocks[0],str(past),'exec'))

old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
g={'__file__':str(old)}
src=old.read_text().split('guard.update(D_at_late=',1)
assert len(src)==2
with redirect_stdout(StringIO()):
 exec(compile(src[0],str(old),'exec'),g)

from flint import fmpz_mod_poly_ctx
p,t0=47,35
M=fmpz_mod_poly_ctx(p)
F=g['Fcurve'].to_dict()
Fr=M([sum(int(F.get((i,j),0))*pow(t0,i,p)for i in range(127))for j in range(37)])
assert Fr.degree()==36 and Fr.gcd(Fr.derivative()).degree()==0
factors=Fr.factor()[1]
assert sorted((h.degree(),m)for h,m in factors)==[(1,1),(7,1),(28,1)]
basefield=GF(p)
for h,m in factors:
 K=Ext(Poly.from_dict({(i,):int(z)for i,z in enumerate(h.coeffs())},(symbols('r0'),),domain=basefield))
 r=K.generator;t=K(t0)
 def rv(poly):
    return sum((K(int(z))*t**int(i)*r**int(j)for (i,j),z in poly.to_dict().items()),K.zero)
 v0,v1=g['sqrs'][0][0],g['sqrs'][0][1]
 a,b,c,d=rv(v0.n),rv(v0.d),rv(v1.n),rv(v1.d)
 assert b!=K.zero and c!=K.zero and d!=K.zero
 xt=-a*d/(b*c)
 A=Chart(K,t,r,xt)
 U=Poly.from_dict(A.U.to_dict(),(symbols('z11'),),domain=K)
 T=Ext(U)
 C=Chart(T,T(t),T(r),T(xt))
 s=T.generator
 Q,ss=C.stage12(s)
 B,remain=divmod(Q,C.x-s)
 assert remain==0 and B.degree()==1 and B[1,]!=T.zero
 # The characteristic-zero Hermite theorem earns this division at a true twelfth.
 x=-B.get((0,),T.zero)/B[1,]
 vs=[norm_ext(y(x))for y in ss]
 assert all(v!=K.zero for v in vs)
 if h.degree()==1:
    assert r==K(16) and xt==K(9)
    assert [int(v.to_ground())for v in vs]==[46,33,39]
print('full degree-36 (47,35) residue fibre: all three simple factors of degrees 1, 7, 28')
print('exact eleventh-factor deflation removes old-clock residue; remaining affine candidates fail all three square norms')
print('complete conditional regular t=35 mod47 exclusion; other residues and stage interval unchanged')
