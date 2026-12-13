#!/usr/bin/env python3
"""Held clean p61 quartic factors: original lower Chart and actual trace only."""
from hashlib import sha256
import json
from pathlib import Path
import re
import resource

resource.setrlimit(resource.RLIMIT_CPU, (16, 18))
resource.setrlimit(resource.RLIMIT_AS, (768 << 20, 768 << 20))

PRIME = 61
CHART = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
JOINT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-joint-three-form-p61-selector"
SSHA = "6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791"
RSHA = "ad92b53e38b043985cacae632ba0498e485e30fdc770383353bab63d83e9447c"
CLEAN = [
    ("2601","20","34"),
    ("3c01","05","03"),
    ("16240a251b0f1a01","1316271b242333","1b35250a32240e"),
    ("16060f301b323a0a2d3801","171a0a1b04180e0b3125","2b0c112903202d08350a"),
    ("0e1f063b240c13053b10382233142c242101","291b3c1d0e0c140f152c2b362b1927140a",
     "0e0c143c1f0b020b0219372e3b3a0f0c04"),
]

class Open(Exception):
    pass

def need(x,label):
    if not x:
        raise Open(label)

def read(slug,name,digest):
    p = Path(__file__).resolve().parent.parent/slug/name
    with p.open("rb") as f:
        b = f.read(32769)
    assert len(b) <= 32768 and sha256(b).hexdigest() == digest
    return b.decode("utf-8")

def from_inputs():
    rec = read(JOINT,"receipt.txt",RSHA)
    rx = (r"^factor ([0-9a-f]+) degree (\d+) multiplicity 1 affine-rank 1 detail "
          r"\[([0-9a-f]+):([0-9a-f]+)\]/- finite-gcd-degree 1 infinity 0 drops - OPEN$")
    a = re.findall(rx,rec,re.M)
    assert [(f,n,d) for f,_,n,d in a] == CLEAN
    assert [int(n) for _,n,_,_ in a] == [1,1,7,10,17]
    s = read(CHART,"replay.py",SSHA)
    m = "\nfrom pathlib import Path"
    assert s.count(m) == 1
    pref = s.split(m,1)[0]
    assert "class Chart:" in pref
    g = {}
    exec(compile(pref,"pinned-original-chart-only.py","exec"),g)
    return g

def compose(f,g):
    z = g.ring.zero
    for i in range(f.degree(),-1,-1):
        z = z*g+f.get((i,),f.ring.domain.zero)
    return z

def inverse(a,b):
    r,s = b,a%b
    u,v = b.ring.zero,b.ring.one
    while s:
        q,w = divmod(r,s)
        r,s = s,w
        u,v = v,u-q*v
    need(r.degree()==0,"fixed marker inverse")
    ans = (u/r[0,]) % b
    assert (ans*a)%b == b.ring.one
    return ans

def field_check(env,fwire,nwire,dwire):
    p = bytes.fromhex(fwire)
    fac = env["Poly"].from_dict({(i,):int(a) for i,a in enumerate(p)},
                               (env["symbols"]("rbar"),),domain=env["GF"](PRIME))
    need(fac.is_irreducible,"authenticated residue modulus irreducible")
    K = env["Ext"](fac)
    one,zero = K.one,K.zero
    r = K.generator
    def ev(a):
        u = zero
        for q in reversed(a):
            u = u*r+K(int(q)%PRIME)
        return u
    def wire(a):
        q = [int(c)%PRIME for c in reversed(a.rep.to_list())]
        assert ev(q) == a and len(q) < len(p)
        return bytes(q).hex() if a!=zero else "-"
    assert ev(p)==zero
    t = K(7)
    den = ev(bytes.fromhex(dwire))
    need(den!=zero,"authenticated projective tenth denominator")
    Y = ev(bytes.fromhex(nwire))/den
    try:
        A = env["Chart"](K,t,r,Y)
    except (AssertionError,ZeroDivisionError) as err:
        raise Open("original old/tenth/eleventh Chart guard unpaid") from err
    x,R = A.x,A.R
    gcd = env["pgcd"]
    H,I,U,old,P = A.H11,A.D11,A.U,A.old11,A.P
    need(A.x10==Y and A.d5(t)==zero and A.d5(2*t)==K(42)
         and P(one)==A.m(one)==zero and P(2*one)==-4*one/3,
         "literal marker or actual tenth calibration")
    tenthrows = A.init_rows([])[:3]
    tenthdet = env["det"]([[a(Y) for a in row[:-1]] for row in tenthrows],one)
    need(tenthdet!=zero,"unit original 3-by-3 tenth pivot")
    need(H.degree()==5 and I.degree()==2 and U.degree()==4 and U[4,]==one
         and gcd(H,I).degree()==gcd(I,old).degree()==gcd(I,U).degree()==0 and old.degree()==6
         and gcd(old,old.diff(x)*x*(x-2)).degree()==0,
         "original head leaders, coprimality, or old singleton separation")

    # Independent literal secant/head read, not a new three-form or r-norm computation.
    fr = r*r*(2-r)
    h = 2+28*r-14*r*r
    need(fr*h!=zero,"original initial harmonic denominator")
    j,e,j2 = -2*r*(2-r)/h, 2-2*r/h, 2*r*r/h
    need(j*j2!=zero,"harmonic constant/Q(2)")
    xi,gamma = one/(2-r),20-8*e+3*j
    zeta = (27-11*r-(2-r)**2*(14*one/3))/h
    a = 3*h/fr
    D = (x-1)*a-6*x-2
    Q = x*x-x*e+j
    c,d = (19*one/2-22/r),(D[1,]-a*zeta)
    need(c*d*(1-2*xi)!=zero,"original old secant unit")
    pi = c/d
    T = x*x-x*(2+xi*pi)+pi
    Zs = (x-2)*zeta+gamma/4
    chi = one-3*j/(2*pi)
    Eell = 2*zeta-2*chi/3-3*e+3*j/2+14*one/3
    need(Eell!=zero,"original ell-plus denominator")
    Lc = (x-2)*(4*zeta/5)+(gamma+2-e)/5-(x-1)*(4*chi/5)
    Dg = T*(3*j)+D*Lc*pi
    Jg = (x-r)*Lc*(pi*a)
    N = A.f(x)*Dg+(x-1)*Q*Jg
    need((Q,T,D)==(A.Q,A.T,A.D) and Q(2*one)==j2
         and gcd(Zs,T).degree()==0 and ((A.VT-A.f(x))*Zs-x*(x-1)*Q)%T==0,
         "same original old frame and safe late heads")
    d10,l10 = Dg(Y),Jg(Y)
    need(d10!=zero and d10*A.v10==N(Y) and ((x-1)*Q)(Y)!=zero,
         "same physical tenth head and old prefactor")
    need(H(one)==I(one) and (H-A.f(x)*I)%Q==0 and (H-A.VT*I)%T==0
         and H(Y)==I(Y)*A.v10,"original lower head contact rows")
    q,rem = divmod(A.square(H,I),old)
    need(rem==0 and q.degree()==4 and q.monic()==U,"true degree-four old cut")

    # Z is the physical variable. Neither Z-2t nor Z-1 cancels in this quartic.
    Z = x
    Psi = compose(A.phi(x),Z/t)
    Theta = (x-one/t)*A.phi(x)
    T0 = (Z-1)*Psi
    DD = A.d5(Z)/132
    need(Theta.degree()==8 and T0==compose(Theta,Z/t)*t
         and Psi.diff(Z)==Z*A.d5(Z) and Psi(zero)==zero,
         "true marker primitive and coordinate transport")
    need(compose(P,Z/t).monic()==DD and DD.degree()==5 and gcd(DD,DD.diff(Z)).degree()==0,
         "fixed monic simple marker quintic")
    need(DD(one)==K(55),"fixed marker quotient Z-1 unit")
    need(DD(2*t)==K(53),"fixed filled factor Z-2t unit")
    need(Psi.degree()==7 and gcd(DD,Psi).degree()==0,"separate fixed primitive Psi unit")
    inv0 = inverse(T0,DD)
    assert inv0==(inverse(Z-1,DD)*inverse(Psi,DD))%DD
    Rz = ((1-Z)**3*(Z-2*t)*compose(H,Z/t)*inv0)%DD
    Ry = compose(Rz,1-Z)
    v = [Ry.get((i,),zero) for i in range(5)]
    e0 = (v[2]+5*v[3]/2+175*v[4]/44)/20
    e1 = -(v[3]+5*v[4]/2)/8
    e2 = v[4]/12
    E = R.from_dict({(i,):q for i,q in enumerate((e0,e1,e2)) if q!=zero})
    assert (E==0)==all(v[i]==zero for i in (2,3,4))

    def wp(g):
        return [wire(g.get((i,),zero)) for i in range(g.degree()+1)]
    return {"factor":fwire,"degree":len(p)-1,"Y":wire(Y),"V10":wire(A.v10),
            "d10":wire(d10),"l10":wire(l10),"tenth-det":wire(tenthdet),"H":wp(H),"I":wp(I),"U":wp(U),
            "old":wp(old),"Theta":wp(Theta),"trace":wp(E),"trace degree":E.degree(),
            "trace-zero excluded":E!=0,"trace-infinity allowed":e2==zero}

def main():
    env = from_inputs()
    paid,zero_excluded = 0,0
    for f,n,d in CLEAN:
        try:
            out = field_check(env,f,n,d)
        except Open as err:
            print("OPEN",f,str(err),flush=True)
            continue
        paid += out["degree"]
        zero_excluded += out["degree"]*int(out["trace-zero excluded"])
        print(json.dumps(out,sort_keys=True,separators=(",",":")),flush=True)
    print("clean geometric roots original lower paid / trace-zero excluded / total",
          paid,zero_excluded,36,flush=True)
    print("No joint match test, no claim on omitted residue or branch lifts.",flush=True)

if __name__ == "__main__":
    main()
