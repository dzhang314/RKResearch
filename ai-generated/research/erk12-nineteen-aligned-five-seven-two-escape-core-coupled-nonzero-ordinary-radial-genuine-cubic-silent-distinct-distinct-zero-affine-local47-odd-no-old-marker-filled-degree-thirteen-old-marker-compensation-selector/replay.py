from pathlib import Path
from hashlib import sha256

base = Path(__file__).resolve().parent.parent
source = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-old-marker-compensation-determinant'
old = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-true-tenth-selector'
donor = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-original-donor-only-selector'

def check(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data

check(source / 'SHA256SUMS', '5d836f0bcd3bc7de394f6830a2cc76f87a3f3d81c181385baf63e02fec0093fd')
check(old / 'SHA256SUMS', '1c3870400db793fe694d35eec3a60424a4d5e0ef5de6800e6cb7dbec598d2fd6')
check(donor / 'SHA256SUMS', '14c26bd84b2081200c8878f11e488f9f8f07bd54a327ee17a7491548f5315a4f')
check(donor / 'OBSERVED.txt', 'bb369702663cb1d4f9ad2afd82603167831ac3d009fc9088447369bedd1ac3b2')
check(donor / 'RECEIPT.sha256', '9d8b7d0643acf6d3756ed4bfb9305e9e04905ada50890929a47a17d826906494')
text = check(old / 'replay.py', '1972c91595aa7f71c94627700b321b15cb0917d7ee1d516ca33a581614e9bf2c').decode()
fence = '\nlplus=R(Q2*inv('
assert text.count(fence) == 1
prefix = text.split(fence, 1)[0]
assert prefix.rstrip().endswith("chi=R(1-3*j*inv(2*pi,'late product 2pi'))")

body = r'''
zero, one = U(0), U(1)
pole_den = R(2*zeta-c(2,3)*chi-3*e+c(3,2)*j+c(14,3))
if pole_den != zero:
    print('OPEN old selector does not reproduce the required ell-plus pole',flush=True)
    raise SystemExit(0)
mu = inv(R(2*t),'fixed exact midpoint denominator')
S = R(2+xi*pi)
T = X**2-X*S+pi
S0 = (X-1)*Q
Zs = XP(beta)+X*zeta
assert Zs == (X-2)*zeta+R(c(1,4)*gamma)
inv(Q.eval(1)*Q.eval(mu)*T.eval(mu)*(1-2*xi),
    'literal, old midpoint and old donor separation units')
KV = (14-3*X**2-3*X)*c(1,12)+((X-1)*((3*X-7)*Q2+Q)).exact(X-2)*inv(3*Q2,'KV Q(2)')
Astar = -KV+(X-2)*D*c(1,12)
inv(Astar.eval(mu),'midpoint old compensated head A_star')

Y = X*R(t)
P = d5(Y)*R(-4*inv(3*A,'marker 3A'))
gZ = Y**4-2*Y**3-3*Y**2+4*Y+5
g = gZ*inv(R(t**4),'monic fixed old marker t^4')
assert P.degree() == 5 and P[5] != zero
assert g.degree() == 4 and g[4] == one
assert P == (X-mu)*g*P[5]
for F in (S0,T):
    if gr(F,g).degree() != 0:
        print('OPEN old resident marker guard fails',flush=True)
        raise SystemExit(0)

L = (X-mu)*(1-X*xi)
C = S0+X*(2-X)*Zs
Lr = L.qr(T)[1]
Cr = C.qr(T)[1]
assert Lr.degree() <= 1 and Cr.degree() <= 1
# Independent expansion: X^2=S X-pi; X^3=(S^2-pi)X-S pi.
C3 = R(1-zeta)
C2 = R(-e-1+2*zeta-beta)
C1 = R(j+e+2*beta)
C0 = R(-j)
assert C == XP([C0,C1,C2,C3])
L_coeff = [R(xi*pi-mu),R(1+mu*xi-xi*S)]
C_coeff = [R(C0-pi*C2-S*pi*C3),R(C1+S*C2+(S*S-pi)*C3)]
assert Lr == XP(L_coeff) and Cr == XP(C_coeff)

def norm(v):
    a0,b0 = v[0],v[1]
    return R(a0*a0+S*a0*b0+pi*b0*b0)
for rem, name in ((X.qr(T)[1],'old T X'),((X-2).qr(T)[1],'old T X-2'),
                  ((1-X*xi).qr(T)[1],'old T 1-xi X'),
                  (S0.qr(T)[1],'old T S0'),(Zs.qr(T)[1],'old T safe Z*'),
                  (Lr,'old T marker numerator'),(Cr,'old T old-head denominator')):
    inv(norm(rem),name)
det = R(L_coeff[0]*C_coeff[1]-L_coeff[1]*C_coeff[0])
assert det == R(Lr[0]*Cr[1]-Lr[1]*Cr[0])
print('fixed degree-thirteen older marker reads',tuple(cc(v) for v in L_coeff),
      tuple(cc(v) for v in C_coeff),flush=True)
print('original old-marker 2x2 determinant',cc(det),flush=True)
if det == zero:
    print('OPEN old-marker determinant is zero',flush=True)
else:
    print('EXCLUDED fixed shallow filled support under paid pole and donor guards',flush=True)
'''
env = {'__file__': str(old / 'replay.py')}
exec(compile(prefix + '\n' + body, str(old / 'replay.py') + ' [old coefficient prefix and one old-marker determinant]', 'exec'), env)
