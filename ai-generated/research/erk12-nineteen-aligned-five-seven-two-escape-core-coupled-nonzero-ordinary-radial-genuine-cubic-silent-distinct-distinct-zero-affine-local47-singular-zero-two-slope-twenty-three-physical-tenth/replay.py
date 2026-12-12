from pathlib import Path
from hashlib import sha256
from itertools import combinations
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc","8679d76e67f9090e3e56ab42431edeefd96aaa2052a3bc821f0ddd4dc0a68c60"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-physical-tenth","6f463cac397cc79eb56db98b689abcc616e46266b8806e767b40bc9bb265bde4"]]
for name,w in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==w
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
src=f.read_text().split('\nfrom pathlib import Path',1)[0]
i=src.index('    Rrows=s.init_rows([])',src.index('class Chart:'))
j=src.index('\n def quo',i)
src=src[:i]+'    self.u=u\n    self.hsafe=zz\n    return\n'+src[j:]
old='    assert A!=K.zero and t!=K.zero and r not in (f0(0),f0(2))\n    kappa=s.H0(r)/(3*A*s.f(r))'
assert src.count(old)==1
src=src.replace(old,'    assert A!=K.zero and t==K.zero and r==f0(2)\n    kappa=f0(-1)')
changes=[
 ('    assert pgcd(Q,x*(x-1)*(x-2)).degree()==0','    assert pgcd(Q,x*(x-2)).degree()==0'),
 ('Gs=s.scalar_quad_interpolant(f0(0),f0(0),(x-2)*s.wh(x)*s.inv2(s.f(x),Q))','Gs=s.scalar_quad_interpolant(f0(0),f0(0),(x-2)*s.wh(x),s.f(x))'),
 ('PL=s.scalar_quad_interpolant(P0,P1,PR)','PL=s.scalar_quad_interpolant(P0,P1,Vraw(x,s.f(x),s.wh(x)),s.f(x))'),
 ('self.R1=s.scalar_quad_interpolant(f0(0),f0(0),3*x*s.wh(x)*s.inv2(s.f(x),Q)/2)','self.R1=s.scalar_quad_interpolant(f0(0),f0(0),3*x*s.wh(x)/2,s.f(x))'),
 ('self.R2=s.scalar_quad_interpolant(f0(0),f0(0),-(x-2)*s.wh(x)*s.inv2(s.f(x),Q))','self.R2=s.scalar_quad_interpolant(f0(0),f0(0),-(x-2)*s.wh(x),s.f(x))'),
 ('def scalar_quad_interpolant(self,y,z,F):','def scalar_quad_interpolant(self,y,z,F,den=1):'),
 ('return l+M*self.rem((F-l)*self.inv2(M,Q),Q)','return l+M*self.rem(self.quo(F-den*l,x-1)*self.inv2((x-2)*den,Q),Q)'),
 ('    if isinstance(hp,list):','    if isinstance(hp,list):\n        hp=[self.quo(q-a,x-1) for q,a in zip(hp,out[0])]'),
 ('out.extend(self.coe2(self.rem(hp,self.Q)))','out.extend(self.coe2(self.rem(self.quo(hp-out[0],x-1),self.Q)))')
]
for a,b in changes:
    assert src.count(a)==1
    src=src.replace(a,b)
S={}
exec(compile(src,str(f),'exec'),S)
K=S['GF'](47)
C=S['Chart'](K,K.zero,K(2))
x=C.x
assert C.Q==(x-1)*(x-31)
G=S['pgcd']
assert G(C.Q,(x-2)*C.f(x))==C.R.one
assert G(C.T,C.Q*x*(x-1)*(x-2))==C.R.one
assert G(C.hsafe,C.T)==C.R.one and G(C.K0+C.K1*C.VT,C.T)==C.R.one
assert (C.f(K.one),C.wh(K.one),C.f(x).diff(0)(K.one),C.wh(x).diff(0)(K.one))==tuple(map(K,(1,0,1,-4*K.one/3)))
D5=S['det'](C.old_data_scalar(lambda x,v,w:C.bb(x,v)),K.one)
assert D5==K(29) and D5!=K.zero
print('true literal (1,1,0) divided-frame determinant and Q roots',D5,(1,31),flush=True)
print('safe old late polynomial and calibrated ell',C.T,C.ell,flush=True)
A1=C.rem(C.VT*C.R1-3*x*C.WT/2,C.T)
A2=C.rem(C.VT*C.R2+(x-2)*C.WT,C.T)
Ds=S['det'](list(map(list,zip(C.coe2(A1),C.coe2(A2)))),K.one)
assert (Ds,C.k,C.u)==tuple(map(K,(26,30,29))) and Ds!=K.zero
print('original two old squares determinant k,u',Ds,C.k,C.u,flush=True)
old=C.init_rows([])
B=C.quo(S['det'](old,C.R.one),(x-1)*(x-2)**2*C.Q*C.T)
assert B==22*x*(x-2) and B.degree()==2
print('physical normalized and deflated B10',B,flush=True)
rows=[[C.quo(r[0],x-2),*r[1:-1],C.quo(r[-1],x-2)]for r in old]
for Y in (K.zero,K(2)):
    ds=[(J,S['det']([[s(Y)for s in rows[i][:-1]]for i in J],K.one))for J in combinations(range(4),3)]
    print('true compensated lower pivots, at residue',Y,ds,flush=True)
    pts=[d for d in ds if d[1]!=K.zero]
    assert len(pts)==4
    j,dd=pts[0]
    v=C.solve_rows([rows[i]for i in j],Y)
    assert v is not None and C.row_check(rows,v,Y)
    h=v[0]
    W=C.P(Y)-C.m(Y)*h
    square=C.square(C.R(h),C.R.one)(Y)
    u=G(C.R(v[2])-x*v[1],C.T)
    expected=((14,1,32),6,0) if Y==K.zero else ((30,5,23),20,0)
    assert (v,W,square)==(list(map(K,expected[0])),K(expected[1]),K(expected[2]))
    assert u==C.R.one
    if Y==K(2):
       assert h==C.k and h+4!=K.zero
       assert all(C.EE[i](Y)==C.FF[i](Y)==K.zero for i in range(3))
    print('true head/scaled unweighted moments/W, square residual, old denominator gcd',v,W,square,u,flush=True)
    if square==K.zero:print('tenth alternative not excluded by this check',Y,flush=True)
