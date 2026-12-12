from pathlib import Path
from hashlib import sha256
from itertools import combinations
from sympy import Poly, symbols
from flint import fmpz_mod_poly_ctx
base=Path(__file__).resolve().parent.parent
parents=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e2-physical-tenth","27c6d2afaed5426e731915d4c990d1683ae8444aaf8aec6a0ad95b1e6491d9fd"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-thirty-two-seventeen-complete","cd6fded46c10afaf87e08a3650a8f908d1d748db02494fca7aaa7a699ec8d392"]]
for name,d in parents:assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/parents[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='640a37a39c9a7ac4a1c29c4b80fc4e055ff58b99fdab47b8109b10aa2168e269'
env={'__file__':str(f)}
exec(compile(f.read_text().split('\nexpect={',1)[0],str(f),'exec'),env)
S,K=env['S'],env['K']
P=fmpz_mod_poly_ctx(47);z0=P.gen()
assert all((z0*z0+36*z0+2)(i)!=0 for i in range(47))
L=S['Ext'](Poly.from_dict({(0,):2,(1,):36,(2,):1},symbols('Z'),domain=K))
z=L.generator
kap=-(80*z+5)/12
n=3*kap
assert n*n+11*n+22==L.zero and n==27*z+34
C=S['Chart'](L,L.zero,L(2),kap)
x=C.x
print('single quadratic field: n, kappa, old Q, old T',n,kap,C.Q,C.T,flush=True)
G=S['pgcd']
assert G(C.Q,C.T)==C.R.one and G(C.Q*C.T,x*(x-1)*(x-2))==C.R.one
assert G(C.T,C.T.diff(0))==C.R.one and G(C.Q,C.Q.diff(0))==C.R.one
assert G(C.K0+C.K1*C.VT,C.T)==C.R.one
fiv=C.old_data_scalar(lambda x,v,w:C.bb(x,v))
print('initial actual fit determinant, compensated ell',S['det'](fiv,L.one),C.ell,flush=True)
assert S['det'](fiv,L.one)!=L.zero
sq=[C.rem(C.VT*C.R1-3*x*C.WT/2,C.T),C.rem(C.VT*C.R2+(x-2)*C.WT,C.T)]
detsq=S['det'](list(map(list,zip(*[C.coe2(u)for u in sq]))),L.one)
assert detsq==22-14*z and detsq!=L.zero
assert (C.k,C.u)==(-22*z-3,4-11*z)
print('unit determinant of both original old squares; k,u',detsq,C.k,C.u,flush=True)
raw=C.init_rows([])
B=C.quo(S['det'](raw,C.R.one),(x-1)*(x-2)**2*C.Q*C.T)
assert B.degree()==2 and B==x*(x-2)*(-14*z-23)
print('unit-leading actual augmented tenth deflation',B,flush=True)
rows=[[C.quo(r[0],x-2),*r[1:-1],C.quo(r[-1],x-2)]for r in raw]
for Y in (L.zero,L(2)):
 piv=[(ids,S['det']([[r(Y)for r in rows[i][:-1]]for i in ids],L.one))for ids in combinations(range(4),3)]
 nz=[(I,d)for I,d in piv if d!=L.zero]
 print('actual compensated tenth residue, coefficient pivots',Y,piv,flush=True)
 assert nz and len(nz)==4
 J,a=nz[0]
 vals=C.solve_rows([rows[i]for i in J],Y)
 assert vals is not None and C.row_check(rows,vals,Y)
 V=vals[0];W=C.P(Y)-C.m(Y)*V
 expect=27*n-1 if Y==L.zero else 34*n+16
 assert V==expect
 dd=C.square(C.R(V),C.R.one)(Y)
 mu=G(C.R(vals[2])-x*vals[1],C.T)
 print('actual head/scaled unweighted tap moments/W, square residual, tap numerator gcd',vals,W,dd,mu,flush=True)
 assert mu==C.R.one
 if Y==L.zero:
    assert dd==-6*z-5 and dd!=L.zero
 else:
    assert dd==L.zero and V==C.k and V+4!=L.zero
    assert vals[1:]==[9-9*z,L(14)] and W==23*z-16
    assert all(C.EE[i](Y)==C.FF[i](Y)==L.zero for i in range(3))
    print('supported tenth residue only; no eleventh calculation',Y,flush=True)
