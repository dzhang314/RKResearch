from pathlib import Path
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-physical-tenth","6f463cac397cc79eb56db98b689abcc616e46266b8806e767b40bc9bb265bde4"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc","6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c"]]
for name,d in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==d
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='c8807ae03eb6cd17ea84a21f278816827ac7bb82092b9373b7d9c3a02b274b07'
S0={'__file__':str(f)}
exec(compile(f.read_text(),str(f),'exec'),S0)
C,L,z,x,S=(S0[i]for i in ('C','L','z','x','S'))
# Execute only after the genuine tenth alternate anchor was paid.
Y=L(2);V=C.k;W=C.P(Y)-C.m(Y)*V
assert (V,W)==(-22*z-3,23*z-16)
col=[]
for j in range(3):
    c=(C.quo(C.EE[j],x-2)+C.quo(C.FF[j],x-2)*V)(Y)
    if j==2:c+=(C.N(Y)-C.D(Y)*V)/12
    col.append(c)
col.append(15*(V-C.f(Y)))
r0=C.init_rows([(Y,V,W)])
assert all(a[-2]==C.R.zero for a in r0)
r11=[[C.quo(a[0],x-2),*a[1:-2],C.R(d),C.quo(a[-1],x-2)]for a,d in zip(r0,col)]
H,I=C.head_minor(r11)
U=C.quo(C.square(H,I),(x-1)*C.Q*C.T*(x-Y))
assert col==[23-16*z,21-6*z,8-18*z,2-z]
print('true alternate-anchor donor column divided by delta',col,flush=True)
assert I==23*x*x+x*(17*z-16)+15*z-13 and I.degree()==2
assert H.degree()==5 and H[5,]==22-19*z
print('compensated physical I/H and their reduced degrees',I,H,I.degree(),H.degree(),flush=True)
print('deflated physical square; reduced degree, value at 2 and common denominator gcd',U,U.degree(),U(Y),S['pgcd'](U,I),flush=True)
assert U==x**4*(3*z-12)+x**3*(23-16*z)+x*x*(8-8*z)+x*(2*z-14)+14*z-21
assert U.degree()==4 and U(Y)==L(22) and S['pgcd'](U,I)==C.R.one
print('full quartic leader paid, no pole X11',flush=True)
