from hashlib import sha256
from pathlib import Path
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

base = Path(__file__).resolve().parent.parent
for name, digest in (
    ('erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-factor-projection','7f9183fb49b48e6bed3a3f8b99ac6ef54fa84de23b9e63f337deaff6af72d48f'),
    ('erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-midpoint-or-filled-projections','04e4b159f39cec72ac27bc56077ac826f919e879ba34ba893b80f08588367e73'),
):
    raw = (base/name/'SHA256SUMS').read_bytes()
    assert sha256(raw).hexdigest() == digest
    for line in raw.decode().splitlines():
        u, path = line.split('  ',1)
        assert sha256((base/name/path).read_bytes()).hexdigest() == u, path

p = 47
U = fmpz_mod_poly_ctx(p)
t = U.gen()
i2 = pow(2,-1,p)
Qt = 528*t**4-528*t**3+180*t**2-24*t+1
L = -40*t*Qt
V0 = 20*t**2*Qt.derivative()
W = V0-L
Ct = 5*t**5+8*t**4+11*t**3+36*t**2+t+7
T0 = 6-40*t
a = (15*t-7)*i2
A = 132*(2*t)**5-330*(2*t)**4+300*(2*t)**3-120*(2*t)**2+40*t-1
G = t*A*L*(t-7)*(t-11)*(t-24)

F1 = -7*V0**3+Ct*V0**2-a*W*V0+9*W**2
E0 = L*(7*T0-8*Ct)+576*W**2
E1 = L*(7*(T0**2-8*L)-8*Ct*T0+32*(15*t-7)*W)
F2 = 8*L*E0**2-T0*E0*E1+E1**2
assert int(F1(1)) == 23 and int(E0(1)) == 31 and int(E1(1)) == 7 and int(F2(1)) == 17
assert 0 <= F1.degree() <= 15 and 0 <= F2.degree() <= 25

def coeffs(P):
    return tuple(int(c) for c in P.coeffs())

def sat(f, guard):
    assert f.degree() >= 0
    hist = []
    while f.degree() > 0:
        d = f.gcd(guard)
        if d.degree() == 0:
            break
        q,r = divmod(f,d)
        assert r.degree() < 0 and q*d == f
        hist.append(d.degree())
        f = q
    return f,tuple(hist)

def ev(poly,u,K):
    q = K(0)
    for a in reversed(poly.coeffs()):
        q = q*u+K(int(a))
    return q

for key, proj, guard in (('I',F1,G*V0*W),('II',F2,G)):
    S, history = sat(proj,guard)
    factors = [] if S.degree() == 0 else S.factor()[1]
    factors = sorted(factors,key=lambda z:(z[0].degree(),coeffs(z[0])))
    assert S.degree() == sum(f.degree()*e for f,e in factors)
    print(key,'projection and guarded degrees',proj.degree(),S.degree(),'guard removals',history,
          't factors',tuple((coeffs(f),e) for f,e in factors),flush=True)
    count = 0
    for f, _ in factors:
        d = f.degree()
        if d % 2 == 0 or d == 1:
            continue
        K = fq_default_ctx(modulus=f,var='a',fq_type='FQ_NMOD')
        kk = K.gen()
        l,V,w,c,z,aa = [ev(h,kk,K) for h in (L,V0,W,Ct,T0,a)]
        assert l != K(0)
        b = w/l
        if key == 'I':
            assert V != K(0) and w != K(0)
            v = -V/l
            assert v != K(0) and 1+v != K(0)
            assert 7*l*v**3+c*v**2+aa*b*v+9*b*b == K(0)
            assert 2*v/(1+v) == 2*V/w
            count += 1
            print(key,'necessary t',coeffs(f),'v',str(v),flush=True)
        else:
            R = fq_default_poly_ctx(K)
            v = R.gen()
            q = v**2*(8*l)+v*z+1
            pv = v**3*(7*l)+v**2*c+v*(aa*b)+9*b*b
            linear = R([ev(E0,kk,K),ev(E1,kk,K)])
            assert q.degree()==2 and (pv*(64*l*l))%q == linear
            g0 = q.gcd(linear)
            g,rem = sat(g0,v*(v+1))
            vfactors = [] if g.degree() == 0 else g.factor()[1]
            assert g.degree() == sum(z.degree()*e for z,e in vfactors)
            left = [(z,e) for z,e in vfactors if z.degree()%2==1]
            count += len(left)
            print(key,'t',coeffs(f),'v gcd degree',g0.degree(),'v guard removals',rem,
                  'necessary',tuple(sorted((z.degree(),e,str(z)) for z,e in left)),
                  flush=True)
    print(key,'open support count',count,flush=True)
