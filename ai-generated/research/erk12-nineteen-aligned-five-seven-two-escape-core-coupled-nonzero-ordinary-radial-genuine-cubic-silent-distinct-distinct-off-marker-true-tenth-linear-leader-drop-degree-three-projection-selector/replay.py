"""Held fixed, exact first phase for a true new tenth on P2=0. No factorization."""
from base64 import b64encode
from hashlib import sha256
from json import dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress

PIN_SHA = "ca11412ef7c8d8ac5ccf8acc859950cfd052a60e914dbd20a48cbacacd86252e"
PIN_COUNT = 11
PIN_BYTES = 256 * 1024
OUT_BYTES = 1536 * 1024
CAPSULE_BYTES = 448 * 1024
M_TERMS = 50000
BITS = 16384
NORM_T = 2670
MUL_CAP = 575


def need(test, message):
    if not test:
        raise ValueError(message)


def read_cap(path):
    with path.open("rb") as f:
        data = f.read(PIN_BYTES + 1)
    need(len(data) <= PIN_BYTES, "source byte cap: " + path.name)
    return data


def authenticate():
    here = Path(__file__).resolve().parent
    data = read_cap(here / "PINNED.tsv")
    need(sha256(data).hexdigest() == PIN_SHA, "exact parent ledger")
    lines = [s.split("\t") for s in data.decode("utf-8").splitlines()]
    need(len(lines) == PIN_COUNT and len({tuple(x) for x in lines}) == PIN_COUNT,
         "fixed parent count")
    for h, path in lines:
        p = Path(path).parts
        need(len(p) == 4 and p[:2] == ("ai-generated", "research")
             and all(x not in ("", ".", "..") for x in p), "exact sibling source path")
        need(sha256(read_cap(here.parent.joinpath(*p[2:]))).hexdigest() == h,
             "exact parent: " + path)


def log(message):
    print("linear-drop-projection:", message, file=sys.stderr, flush=True)


def d5(X):
    return 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def mdeg(p):
    return tuple(int(v) for v in p.degrees()) if p != 0 else (-1, -1, -1)


def mcap(p, dx, dr, dt, label):
    need(all(a <= b for a, b in zip(mdeg(p), (dx, dr, dt))) and len(p) <= M_TERMS,
         "multivariate degree/term cap: " + label)
    need(all(int(v).bit_length() <= BITS for v in p.coeffs()),
         "multivariate height cap: " + label)
    return p


def exact_m(a, b, label):
    need(b != 0, "nonzero multivariate divisor: " + label)
    q, r = divmod(a, b)
    need(r == 0 and q*b == a, "exact multivariate division/multiply-back: " + label)
    return q


def exact_u(a, b, label):
    need(bool(b), "nonzero univariate divisor: " + label)
    q, r = divmod(a, b)
    need(not r and q*b == a, "exact univariate division/multiply-back: " + label)
    return q


def prim(Z, a):
    need(bool(a), "primitive nonzero polynomial")
    c = int(a.content())
    if a.leading_coefficient() < 0:
        c = -c
    q = exact_u(a, Z([c]), "signed integer content")
    need(q.content() == 1, "primitive output")
    return q, c


def slice_m(C, p, i, cap):
    bins = [{} for _ in range(cap+1)]
    for e, a in p.to_dict().items():
        j = e[i]
        need(0 <= j <= cap, "multivariate slice degree")
        k = list(e)
        k[i] = 0
        bins[j][tuple(k)] = a
    return tuple(C.from_dict(g) if g else C.constant(0) for g in bins)


def rcoeff(Z, p, dr, dt):
    ds = mdeg(p)
    need(ds[0] <= 0 and ds[1] <= dr and ds[2] <= dt, "non-X r,t coefficient input")
    out = [[0]*(ds[2]+1) for _ in range(max(0, ds[1])+1)]
    for (i, j, k), a in p.to_dict().items():
        need(i == 0, "only r and t in coefficient table")
        out[j][k] = int(a)
    return tuple(Z(a) for a in out)


def content(Z, a, label):
    g = Z([0])
    for p in a:
        g = g.gcd(p)
    need(bool(g), "nonzero coefficient content: " + label)
    if g.leading_coefficient() < 0:
        g = -g
    q = tuple(exact_u(p, g, label) for p in a)
    need(tuple(p*g for p in q) == a, "complete coefficient-content multiply-back")
    return g, q


def encode(p):
    return ("\n".join(format(int(a), "x") for a in p.coeffs()) + "\n").encode("ascii")


def info(p):
    raw = encode(p)
    return {"degree": p.degree(), "height_bits": int(p.height_bits()),
            "sha256": sha256(raw).hexdigest(), "wire_bytes": len(raw)}


def info_m(p):
    return {"X_r_t_degrees": mdeg(p), "terms": len(p)}


class Cubic:
    def __init__(self, Z, a):
        need(len(a) == 4 and bool(a[3]), "global cubic r leader")
        self.Z = Z
        self.alpha = a[3]
        self.zero, self.one = Z([0]), Z([1])
        self.products = 0
        self.cb = (self.mul(self.mul(a[0], self.alpha), self.alpha),
                   self.mul(a[1], self.alpha), a[2])

    def mul(self, a, b):
        self.products += 1
        need(self.products <= MUL_CAP, "fixed native t-product cap")
        p = a*b
        need(p.degree() <= NORM_T and abs(int(p.height_bits())) <= BITS,
             "fixed native t-product degree/height cap")
        return p

    def powers(self, n):
        a = [self.one]
        for _ in range(n):
            a.append(self.mul(a[-1], self.alpha))
        return a

    def reduce_hom(self, S, ap):
        # Raw coefficients of alpha^D*S(u/alpha), in ascending u.
        D = len(S)-1
        need(0 <= D <= 54 and len(ap) > D, "fixed r width and alpha powers")
        raw = [self.mul(z, ap[D-i]) for i, z in enumerate(S)]
        raw += [self.zero]*max(0, 3-len(raw))
        row = raw[:]
        sub = [self.zero]*max(0, D-2)
        for i in range(D, 2, -1):
            c = row[i]
            sub[i-3] = c
            row[i] = self.zero
            if c:
                for j, b in enumerate(self.cb):
                    row[i-3+j] = row[i-3+j] - self.mul(c, b)
        rep = tuple(row[:3])
        back = list(rep) + [self.zero]*(len(raw)-3)
        for i, c in enumerate(sub):
            if c:
                back[i+3] = back[i+3] + c
                for j, b in enumerate(self.cb):
                    back[i+j] = back[i+j] + self.mul(c, b)
        need(back == raw and all(z == 0 for z in row[3:]), "full monic-u multiply-back")
        bnd = max(z.degree() for z in S) + 13*D
        need(all(not z or z.degree() <= bnd-13*i for i, z in enumerate(rep)),
             "retained u-weight bound")
        return rep

    def step(self, v):
        a, b, c = v
        h0, h1, h2 = (self.mul(c, g) for g in self.cb)
        w = (-h0, a-h1, b-h2)
        need((w[0]+h0, w[1]+h1, w[2]+h2) == (self.zero, a, b),
             "companion column multiply-back")
        return w

    def norm(self, v):
        w = self.step(v)
        h = self.step(w)
        (a, b, c), (d, e, f), (g, j, i) = tuple(zip(v, w, h))
        m = self.mul
        return (m(a,m(e,i)-m(f,j)) - m(b,m(d,i)-m(f,g))
                + m(c,m(d,j)-m(e,g)))


def data(fl):
    C, Z = fl.fmpz_mpoly_ctx.get(("X", "r", "t"), "lex"), fl.fmpz_poly
    X, r, t = C.gens()
    z, dx = 2-r, X-2
    fr, f = r*r*z, -X*X*dx
    A, B = d5(2*t), d5(t)
    b = 528*t**4-528*t**3+180*t*t-24*t+1
    ell = 1584*t**4-1320*t**3+360*t*t-36*t+1
    v = 4*b
    b1 = 3-40*t
    b2 = -2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
    b3 = -528*t**5
    h = 2+b1*r+(b2+2*b3)*r*r
    H0r = 2+b1*r+b2*r*r+b3*r**3
    whalf = -40*t*b
    w = 2*whalf
    jh, qhalf = -2*r*z, whalf*r*r
    qh = 2*qhalf
    eh = 2*h-r*z-qhalf
    g2 = 2*h+2*qh+r*z
    Mh = qh+g2
    N0 = ell*z-2*b
    Za = b*g2-z*N0
    vg = 2*b*g2
    vh = v*h
    Znum = Za*dx+vg
    c = 2*N0
    d = b*(4*h-g2)+z*N0-b*(3*A+4*b3)*fr
    p = r*z*c
    xp = r*N0*(z+whalf*r)
    TT = d*X*X-(2*d+xp)*X+p
    Qh = h*X*X-eh*X+jh
    Bo = (X-1)*Qh
    Dm = A*fr
    Dn = -3*X*Dm+(16*B-5*A)*fr+4*H0r*(X-1)
    Jn = 4*h*(X-r)
    mn = Dm+(A+4*B)*fr*dx+H0r*(X-1)*dx
    Pn = -4*fr*d5(t*X)
    w3 = X*X*(X-1)*(3*X-7)
    need(mcap(TT,2,3,9,"true old T numerator") != 0
         and X*Dn*vh-Jn*Znum == 4*h*TT, "original second secant multiply-back")
    need(4*h*(Pn-mn*f-Dm*w3) == dx*Bo*Jn, "original marker square input")
    for label, g, dr, dt in (
        ("old h",h,2,5), ("old q_h",qh,2,5), ("old j_h",jh,2,0),
        ("Z numerator",Znum,2,9), ("C_p",c,1,4), ("D_p",d,3,9),
        ("D_m",Dm,3,5), ("physical h2 scale",fr,3,0)):
        need(mcap(g,1,dr,dt,label) != 0, "nonzero formal scale: " + label)

    phi = (2*Za+v*(-3*eh-3*r*z+4*h))*c-2*v*d
    La = 4*(Za*c-vh*c-3*v*d)*dx+(4*vg+2*vh-v*eh)*c-4*(vh*c+3*v*d)
    mcap(phi,0,3,13,"Phi numerator")
    mcap(La,1,3,13,"calibrated L_c numerator")
    Xina = 12*phi*(X-1)-15*v*c*qh*dx-2*La
    P0 = -2*r*z*b*(z*ell-40*t*r*b)
    P1 = (4*z*b*b*(1-20*t*r)+2*b*z*N0+(4*r-6)*b*(vh-Za)
          -3*r*b*b*qh-b*N0*qhalf-b*N0*r*z-2*z*N0**2
          -4*b*N0*h+6*b*b*(3*A+4*b3)*fr)
    P2 = ell**2*z**3+ell*z*b*(4*h-g2-2*z)+3*b*b*(qh-(A+8*b3)*fr)
    for idx, Pj, dt in ((0,P0,9),(1,P1,13),(2,P2,13)):
        mcap(Pj,0,3,dt,"literal tenth P"+str(idx))
    need(16*h*c*(P0+X*P1+X*X*P2) ==
         60*Dm*vh*c*b*X*X+b*Jn*Xina-4*h*N0*X*La,
         "full original affine head cross, all three coefficients")
    need(slice_m(C,P1,1,3)[0] == -16*ell**2
         and slice_m(C,P2,1,3)[0] == 8*ell**2
         and (int(P1(0,1,0)),int(P2(0,1,0))) == (-13,7),
         "literal P1 not proportional to P2")
    p2 = rcoeff(Z,P2,3,13)
    need(len(p2) == 4 and max(a.degree() for a in p2) == 13, "exact P2 bidegree")
    P2c, _ = content(Z,p2,"P2 scale content")
    need(P2c.degree() == 0, "no vertical content in P2")

    beta = h*c+2*d
    C0 = (Za-2*b*(9*h+3*qh-2*eh))*c*qh-b*c*Mh*r*(2*z+w*r)+2*v*d*Mh
    C1 = 3*b*c*qh*(3*qh+4*h-eh)+2*b*d*qh+v*d*Mh
    old_cols = (6*qh*((v*beta-Za*c)*dx+v*beta-vg*c)*
                ((v*qh+4*Za)*dx+2*v*Mh),
                6*Znum*(C0+C1*dx),
                -qh*phi*dx*Znum)
    Tcols = slice_m(C,TT,0,2)
    need(Tcols[2] == d, "true old T leading scale")
    old_rems = []
    for e in old_cols:
        ec = slice_m(C,mcap(e,2,7,27,"old quadratic read"),0,2)
        pair = (d*ec[0]-Tcols[0]*ec[2],d*ec[1]-Tcols[1]*ec[2])
        need(pair[0]+X*pair[1]+ec[2]*TT == d*e, "old read pseudo multiply-back")
        old_rems.append(tuple(mcap(qi,0,10,36,"old linear remainder") for qi in pair))
    O0, O1 = tuple(zip(*old_rems))
    old_minor = mcap(O0[1]*O1[2]-O0[2]*O1[1],0,20,72,"actual old square minor")
    at11 = lambda q: int(q(0,5,6)) % 11
    o_scale = 6*vh*vh*c*qh*d
    need(at11(o_scale) == 4
         and tuple(tuple(map(at11,row)) for row in (O0,O1)) == ((6,10,3),(0,7,8)),
         "independent corrected old-square witness in X basis")
    log("literal old coefficients and head cross verified")

    return (C,Z,X,r,t,z,dx,f,A,b,h,qh,eh,jh,vh,v,c,d,TT,Tcols,
            Dm,mn,Dn,Jn,Qh,Bo,w3,La,P0,P1,P2,p2,P2c,old_minor,O0,O1)


def make_selector(D):
    (C,Z,X,r,t,z,dx,f,A,b,h,qh,eh,jh,vh,v,c,d,TT,Tcols,
     Dm,mn,Dn,Jn,Qh,Bo,w3,La,P0,P1,P2,p2,P2c,minor,O0,O1) = D
    gam = 15*qh+6*(4*h-eh)
    lb, le = -3*qh*X-gam*dx, 2*qh*dx
    rb = -(X-1)*((9*qh+6*h)*X-3*jh+gam*(3*X-7))
    re = 2*(X-1)*(qh*(3*X-7)+Qh)
    fb, fe = 6*X*X, 2*f
    need(f*rb+lb*w3 == Bo*fb and f*re+le*w3 == Bo*fe,
         "actual shifted interpolant multiply-back")
    IA = 15*A*r*v*jh*TT+Dn*La
    GA = Jn*La
    HH = h*f*IA+Bo*GA
    for p, dxcap, rcap, tcap, name in (
            (IA,2,6,18,"raw first coefficient"),
            (GA,2,6,18,"raw head correction"),
            (HH,5,8,23,"common head numerator")):
        mcap(p,dxcap,rcap,tcap,name)
    def new_read(L,R,F):
        return h*IA*(IA*(4*h*Dm*F+dx*Jn*L)+GA*(4*Dm*R-4*mn*L))
    row_n = (24*Dm*HH*(qh*GA+4*h*IA),
             new_read(lb,rb,fb), new_read(le,re,fe))
    for q in row_n:
        mcap(q,7,19,51,"one scaled original first-cut square row")
    at11 = lambda q: int(q(0,5,6)) % 11
    sI = 5*A*r*vh*d
    sN = 24*h*h*Dm*sI*sI
    need((at11(sI),at11(sN),at11(IA),at11(GA)) == (3,3,5,0)
         and tuple(map(at11,row_n)) == (0,3,4),
         "independent original origin cut witness, common first-head scale")
    raw = mcap(det3((O0,O1,row_n)),7,39,123,"augmented original first-cut square")
    need(raw != 0, "nonzero augmented square")
    gc = Tcols[2].gcd(Tcols[1]).gcd(Tcols[0])
    need(gc != 0, "nonzero exact content of the old T")
    if gc.leading_coefficient() < 0:
        gc = -gc
    dprim = exact_m(d,gc,"old coefficient-content guard divides D_p")
    Tprim = exact_m(TT,gc,"primitive old T")
    need(mdeg(Tprim)[0] == 2 and dprim != 0, "true primitive T degree/scale")
    J = mcap(exact_m(raw,Tprim,"old T deflation"),5,39,123,"true degree<=5 quotient")
    need(J != 0, "nonzero divided first square")
    JC = slice_m(C,J,0,5)
    power, S = C.constant(1), JC[5]
    for i in range(4,-1,-1):
        power = power*P1
        S = -P0*S+JC[i]*power
    S = mcap(S,0,54,188,"homogeneous literal linear substitution")
    need(S != 0, "nonzero actual S on the full plane")
    tab = rcoeff(Z,S,54,188)
    co, S0 = content(Z,tab,"whole pure-t S content")
    log("original square deflated and linear receiver substituted")
    return (S0,co,info_m(gc),info_m(Tprim),info_m(raw),info_m(J),info_m(S))


def run(fl):
    D = data(fl)
    Z = D[1]
    p2, P2c, old_minor = D[31:34]
    cub = Cubic(Z,p2)
    ap = cub.powers(54)
    md = rcoeff(Z,old_minor,20,72)
    rm = cub.reduce_hom(md,ap)
    alpha, ac = prim(Z,cub.alpha)
    out = {"scope": "real separated off-marker RANK-TWO old square, new true linear tenth only",
           "P2_r_degree": 3, "P2_t_coeff_content": info(P2c),
           "alpha3_primitive": info(alpha), "alpha3_integer_scale": format(ac,"x"),
           "alpha3_hex_ascending": encode(alpha).decode("ascii"),
           "old_minor_X_r_t": mdeg(old_minor),
           "old_minor_u_remainders": [info(p) for p in rm],
           "old_witness_mod11": [[6,10,3],[0,7,8]],
           "auxiliary_t_denominators": [],
           "untouched": ["true Q/T tenth repeats","genuine quadratic remainder",
                         "other earlier chronological guards"]}
    if all(not p for p in rm):
        out["status"] = "EMPTY: primitive P2 divides the actual old minor over Q[t,r]"
        out["alpha3_scope"] = "also covered by full polynomial old-minor divisibility"
        out["native_t_products"] = cub.products
        return out
    S0, co, gci, Tpi, rawi, ji, si = make_selector(D)
    out["new_witness_mod11"] = [0,3,4]
    out["coefficient_metadata"] = {"old_T_content":gci,"old_T_primitive":Tpi,
                                   "raw_augmented_square":rawi,"T_divided_square":ji,
                                   "S_r_t":si}
    cp, cc = prim(Z,co)
    out["S_content_primitive"] = info(cp)
    out["S_content_integer_scale"] = format(cc,"x")
    out["S_content_hex_ascending"] = encode(cp).decode("ascii")
    rd = len(S0)-1
    hrep = cub.reduce_hom(S0,ap)
    n = cub.norm(hrep)
    need(n and n.degree() <= 2670 and abs(int(n.height_bits())) <= BITS,
         "nonzero exact integer norm (zero means OPEN)")
    alpha_power = cub.mul(ap[rd],ap[rd])
    R = exact_u(n,alpha_power,"native norm / alpha^(2 rdeg)")
    cap = 13*rd+3*max(g.degree() for g in S0)
    need(bool(R) and 0 <= R.degree() <= cap <= 1266, "true padded resultant degree cap")
    R0, rc = prim(Z,R)
    out["native_t_products"] = cub.products
    out["resultant_t_cap"] = cap
    out["padded_r_degree"] = rd
    out["S_primitive_u_remainders"] = [info(p) for p in hrep]
    out["norm"] = info(n)
    out["alpha_denominator_power"] = 2*rd
    out["resultant_primitive"] = info(R0)
    out["resultant_integer_scale"] = format(rc,"x")
    out["alpha_S_content_overlap_degree"] = alpha.gcd(cp).degree()
    out["alpha_resultant_overlap_degree"] = alpha.gcd(R0).degree()
    out["S_content_resultant_overlap_degree"] = cp.gcd(R0).degree()
    out["alpha3_scope"] = "retain every alpha3=0 specialization"
    out["S_content_scope"] = "retain every S-coefficient-content zero specialization"
    out["necessary_scale_union"] = ["alpha3_primitive","S_content_primitive","resultant_primitive"]
    out["status"] = "COMPLETE projection only; retained supports necessary, no lifts"
    wire = encode(R0)
    if len(wire) <= 6 * 1024 * 1024:
        b64 = b64encode(compress(wire,6)).decode("ascii")
        if len(b64) <= CAPSULE_BYTES:
            out["resultant_capsule"] = {"format":"zlib+base64 of ascending signed lowercase hex, one coefficient per LF",
                                        "data":b64}
    return out


def timeout(_s, _f):
    raise TimeoutError("fixed wall-clock cap; no validated projection")


def main():
    need(len(sys.argv) == 1 and __debug__, "fixed argumentless held program")
    setrlimit(RLIMIT_CPU,(55,58))
    setrlimit(RLIMIT_AS,(768*2**20,768*2**20))
    signal(SIGALRM,timeout)
    alarm(63)
    authenticate()
    import flint as fl
    need(fl.__version__ == "0.9.0", "fixed Python-FLINT interface")
    log("all pinned parent bytes authenticated")
    rec = run(fl)
    out = dumps(rec,sort_keys=True,separators=(",",":"))
    need(len(out.encode("utf-8"))+1 <= OUT_BYTES, "fixed bounded receipt")
    print(out,flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
