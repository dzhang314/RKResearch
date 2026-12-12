from ast import literal_eval
from hashlib import sha256
from pathlib import Path
from json import loads

base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets\",\"a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-exact-r2-disc\",\"604f6ebcef70686f875af72a1df114c8a90782a45c234fcc7cbc137abe7bf300\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nine-twenty-three-physical-disc\",\"0a34c4c76986c393cafd975d06ea600f3bc486b940276643061460bc7e0a2991\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonunit-literal-one-disc\",\"1f542990013fcfea7a3993ea03108d0f4cd62fa5c4942ebf0d07693ace2a7995\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-virtual-old-clock-discs\",\"911357b31bee96d89d47e4b1432b2d89ef57b76de4e6c99f3b4e1b66588e2c25\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc\",\"898a5ef5533dd1d00d97c5d4bf0d1e69542c7cdfbabf5bbf91f63868c6c84754\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-simple-factor-coverage\",\"e681950b93426e004749ec505fb9fa7c644f3c4e3d9cc6dc3d7ac439c1075160\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-double-root-disc\",\"e285152fb33b84df9e215ad4442442a47bfe96f293431d0260ca6f1007d1561a\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc\",\"1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-two-leading-drop-disc\",\"54ab46fb79e2c7744272db2d247c92e6f2e9725da91355832845d0d1af8d7add\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-augmented-square-discs\",\"ec7b9a7432586cea4bf4beb5cbbfbb72886330796372d7031e9671bd9ec82b4a\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs\",\"c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc\",\"8679d76e67f9090e3e56ab42431edeefd96aaa2052a3bc821f0ddd4dc0a68c60\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc\",\"6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-projective-nonintegral-r-narrowing\",\"1a8182d5bd42fe57aa7252586fc40eba6c3379a4c261d12769df5e5698719cf4\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-fibre-47-35-exit\",\"e014238f2b13fc359ea3c573ca4e48ee845d17e4dfe48f23c24d477ba3d2af08\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree\",\"9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection\",\"119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2\"]]")
for q,h in pins:
    assert sha256((base/q/'SHA256SUMS').read_bytes()).hexdigest()==h,q
census=(base/pins[0][0]/'replay.expected.txt').read_text().splitlines()
def line(x):
    return next(q for q in census if q.startswith(x))
leader=set(literal_eval(line('leader-drop ')[len('leader-drop '):]))
singular=set(literal_eval(line('singular ')[len('singular '):]))
thin={q[0] for q in literal_eval(line('thin ')[len('thin '):])}
flat={(3,2),(9,23),(36,42),(37,15),(37,18),(41,43)}
for t,r in flat:
    line(f'smooth rank-zero: ({t}, {r}) ')
closed_singular={(2,22),(4,25),(4,35),(10,7),(24,42),(32,14),(45,27)}
open_singular={(11,36),(32,1),(32,17),(33,2),(33,8),(33,39),(38,2)}
assert len(leader|singular|thin|flat)==32
assert singular==closed_singular|open_singular and not closed_singular&open_singular
assert thin=={(3,14),(5,0),(37,11)}
assert leader=={(0,2),(0,9),(0,19),(0,28),(0,36),(0,42),(0,43),(0,45),(30,0)}
print('32 rational affine cells: 9 smooth plus 7 singular covered (under stated paid hypotheses); 7 singular and 9 leader-drop open')

P=47
def mod(a):
    return a%P
def div(a,b):
    return mod(a*pow(mod(b),-1,P))
def D5(z):
    return mod(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
def H0(t,r):
    return mod(2+(3-40*t)*r-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*r*r-528*t**5*r**3)
def gates(t,r):
    A,B=D5(2*t),D5(t)
    f=mod(r*r*(2-r));hr=H0(t,r)
    if f==0:
        return A,f,hr
    k=div(hr,3*A*f)
    q2=mod(-528*t**5+3*A*k)
    q1=mod(-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)-6*A*k+r*q2)
    q0=mod(3-40*t+r*q1)
    assert mod(r*q0+2)==0
    e,j,a=div(-q1,q2),div(q0,q2),div(4*q2,A)
    xi,gam=div(e-2,j),mod(20-8*e+3*j)
    zn=mod(-6+div(16*B-5*A,A)+12*k+div(a*gam*(xi*r-1),4))
    zd=mod(a*r*(1-2*xi))
    if zd==0:
        return xi,zn,zd
    z=div(-zn,zd)
    l=mod(-3+12*k-a*z)
    return xi,zn,zd,l,mod(a*r*(div(gam,4)-2*z))
for q,want in {
 (32,1):(36,20,21,0,0),(32,17):(1,36,42,0,11),
 (33,2):(38,0,0),(38,2):(9,0,0),(0,2):(46,0,0),(30,0):(4,0,2),
 (33,8):(24,42,0),(33,39):(24,42,0),
}.items():
    assert gates(*q)==want
    print('open residue guard data',q,want)
for t,r in sorted(leader-{(0,2),(30,0)}):
    assert gates(t,r)==(24,0,0)
print('seven other affine t=0 cells fail both reduced secant entries; no exclusion')

# Extract only the normalized old input formulas from the exact (4,25) packet.
old=base/pins[12][0]/'replay.py'
sym=base/pins[-1][0]/'replay.py'
assert sha256(old.read_bytes()).hexdigest()=='01c11fdfac6e18cc3d9bf43747ce741faff54efc743bd7db6393ac8fc5f69f16'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
raw=old.read_text()
mark='src=sym.read_text()'
stop="K=S['GF'](47)"
a,b=raw.index(mark),raw.index(stop)+len(stop)
sub=raw[a:b]
mark='S={}\nexec(compile(code,str(sym)'
hook="""L=s.rem((hh*s.quo(AA+BB*s.f(x),S)+BB)*s.inv2(hh*s.quo(K0+K1*s.f(x),S)+K1,T),T)"""
replacement="""self.ledger=(s.rem(hh*s.quo(K0+K1*s.f(x),S)+K1,T),s.rem(hh*s.quo(AA+BB*s.f(x),S)+BB,T))
        return"""
assert sub.count(mark)==1
sub=sub.replace(mark,f'assert code.count({hook!r})==1\ncode=code.replace({hook!r},{replacement!r})\n'+mark)
data={'sym':sym}
exec(compile(sub,str(old),'exec'),data)
K,S=data['K'],data['S']
C=S['Chart'](K,K(11),K(36));x=C.x
assert C.Q==C.T==x*x+10*x+1
kd,kn=C.ledger
assert kd==0 and kn==8*x+9
assert S['pgcd'](kn,C.T).degree()==0
print('open compensated calibration at (11,36): Q=T=X^2+10X+1, denominator identically zero, numerator unit 8X+9')
print('extension residues and projective r cases are separate from the 32 rational affine cells')
