from hashlib import sha256
from pathlib import Path
from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

base = Path(__file__).resolve().parent.parent
for name, digest in (
    ('erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-midpoint-or-filled-projections','04e4b159f39cec72ac27bc56077ac826f919e879ba34ba893b80f08588367e73'),
    ('erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-cubic-affine-depth-split','aab7a7a2c737562ccabfcae2a89b031c2ef75415785cb9b0f1d9d8ea04de64f9'),
    ('erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-clock-determinant-and-midpoint-depth','0eeee77194821d869b402003e3e3a7496fe5a3259c779746ccf866ca1ca70698'),
):
    contents = (base/name/'SHA256SUMS').read_bytes()
    assert sha256(contents).hexdigest() == digest
    for line in contents.decode().splitlines():
        h, fn = line.split('  ',1)
        assert sha256((base/name/fn).read_bytes()).hexdigest() == h, fn

p = 47
i2, i4, i8 = (pow(n,-1,p) for n in (2,4,8))
C = fmpz_mod_mpoly_ctx.get(('t','r'),p,'lex')
t,r = C.gens()
zero = C.constant(0)

def d5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1

A,B = d5(2*t),d5(t)
Qt = 528*t**4-528*t**3+180*t**2-24*t+1
L = -40*t*Qt
h0,h3,Ch = 3-40*t,-528*t**5,20*t-2-20*t*Qt
assert L == 1+h0+2*Ch
M = -h3-11*i4*A+4*B
U0,V0 = 5*Ch+2*h0-2*M+3*i2,-8*Ch-3*h0+4*M-2
assert 2*U0+V0 == L
W = V0-L
assert W == 4*t**5+28*t**4+18*t**3+17*t**2+40*t
Ct = 5*t**5+8*t**4+11*t**3+36*t**2+t+7
E = r*r*(2-r)*L
EK = L*(2+h0*r+Ch*r*r)
Ee = L*(2-r)*(2+h0*r)
Ej = -2*r*(2-r)*L
Ega = L*(8+(4+4*h0)*r+(8*h0+20*Ch+6)*r*r)
Ebc = -(2-r)*(U0*r+V0)
Ezc = i8*Ega-i2*Ebc
D1 = -3*A*E+4*(EK-E*h3)
D0 = (16*B-5*A)*E-4*(EK-E*h3)
P = 7*L**3*r**3+9*W**2*(2-r)**3+i2*(15*t-7)*W*L*r*(2-r)**2+Ct*L**2*r*r*(2-r)
Qh = EK-2*t*Ee+4*t*t*Ej
Ql = D1+2*t*D0-4*(1-2*t*r)*(Ezc+2*t*Ebc)
assert P.degrees()[0]<=15 and P.degrees()[1]==3
assert Qh.degrees()[0]<=12 and Qh.degrees()[1]<=2
assert Ql.degrees()[0]<=12 and Ql.degrees()[1]<=3
admiss_t = t*A*L*(t-7)*(t-11)*(t-24)
admiss = admiss_t*r*(2-r)

def msat(f):
    assert f != zero
    removed = []
    while True:
        g = f.gcd(admiss)
        if g.total_degree() <= 0:
            return f, tuple(removed)
        q, rem = divmod(f,g)
        assert rem == zero and g*q == f
        removed.append(tuple(g.degrees()))
        f = q

PP, prem = msat(P)
P0 = fmpz_mod_poly_ctx(p)

def TU(f):
    assert f != zero and f.degrees()[1] == 0
    entries = f.to_dict()
    return P0([int(entries.get((i,0),0))%p for i in range(f.degrees()[0]+1)])

def coeffs(f):
    return tuple(int(c) for c in f.coeffs())

def sat_uni(f, guard):
    hist = []
    while f.degree() > 0:
        g = f.gcd(guard)
        if g.degree() <= 0:
            break
        q, rem = divmod(f,g)
        assert rem.degree() < 0 and q*g == f
        hist.append(g.degree())
        f = q
    return f,tuple(hist)

def columns(f):
    data = {}
    for (i,j),v in f.to_dict().items():
        data.setdefault(int(j),{})[int(i)] = int(v)%p
    return [data.get(j,{}) for j in range(f.degrees()[1]+1)]

def eval_cols(cols,u,R,wrap):
    out = []
    for D in cols:
        c = wrap(0)
        for i in range(max(D,default=-1),-1,-1):
            c = ((c*u+D.get(i,0))%p if isinstance(u,int) else
                 c*u+wrap(D.get(i,0)))
        out.append(c)
    return R(out)

for label, raw, cap in (('harmonic',Qh,66),('late',Ql,81)):
    QQ,qrem = msat(raw)
    common = PP.gcd(QQ)
    print(label,'input guard removals',prem,qrem,'common bidegree',tuple(common.degrees()),flush=True)
    if common.degrees()[1] > 0:
        print(label,'open shared positive-r component',sorted(common.to_dict().items()),flush=True)
        continue
    both_vertical = PP.degrees()[1] == QQ.degrees()[1] == 0
    proj = common if both_vertical else PP.resultant(QQ,1)
    assert proj != zero and proj.degrees()[1] == 0
    assert proj.degrees()[0] <= cap
    R_t0 = TU(proj)
    R_t,trem = sat_uni(R_t0,TU(admiss_t))
    tparts = [] if R_t.degree()==0 else R_t.factor()[1]
    tparts = sorted(tparts,key=lambda z:(z[0].degree(),coeffs(z[0])))
    assert R_t.degree() == sum(f.degree()*m for f,m in tparts)
    print(label,'projection degree',R_t0.degree(),'t guard removal degrees',trem,
          't factors',tuple((coeffs(f),m) for f,m in tparts),flush=True)

    PC,QC = columns(PP),columns(QQ)
    opens = 0
    for ft,tm in tparts:
        d = ft.degree()
        if d%2 == 0:
            continue
        if d == 1:
            R = P0
            u = (-int(ft[0]))%p
            wrap = lambda x: int(x)%p
        else:
            K = fq_default_ctx(modulus=ft,var='a',fq_type='FQ_NMOD')
            R = fq_default_poly_ctx(K)
            u = K.gen()
            wrap = K
        x = R.gen()
        a,b = eval_cols(PC,u,R,wrap),eval_cols(QC,u,R,wrap)
        if a.degree()<0 and b.degree()<0:
            opens += 1
            print(label,'t',coeffs(ft),'open vertical fiber: both specialized rows vanish',flush=True)
            continue
        g0 = a.gcd(b)
        g,rem = sat_uni(g0,x*(2-x))
        rparts = [] if g.degree()==0 else g.factor()[1]
        assert g.degree() == sum(f.degree()*m for f,m in rparts)
        keep = [(f,m) for f,m in rparts if f.degree()%2 == 1 and not(d==1 and f.degree()==1)]
        opens += len(keep)
        print(label,'t',coeffs(ft),'raw r gcd',g0.degree(),'r guard removal degrees',rem,
              'r factors',tuple(sorted((f.degree(),m) for f,m in rparts)),
              'necessary',tuple(sorted((f.degree(),m,str(f)) for f,m in keep)),flush=True)
    print(label,'open support count',opens,flush=True)
