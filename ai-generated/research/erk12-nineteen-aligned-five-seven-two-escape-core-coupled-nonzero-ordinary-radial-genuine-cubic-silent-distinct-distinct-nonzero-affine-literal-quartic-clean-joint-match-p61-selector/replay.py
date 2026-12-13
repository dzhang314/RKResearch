#!/usr/bin/env python3
"""Held p61 quartic clean match, only four already-paid lower and trace wires."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU, (20, 22))
resource.setrlimit(resource.RLIMIT_AS, (768 << 20, 768 << 20))
CP = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
LP = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
MP = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-nonzero-trace-joint-match-selector-typed-coefficients"
PAID = ("2601","16240a251b0f1a01","16060f301b323a0a2d3801",
        "0e1f063b240c13053b10382233142c242101")

class Open(Exception):
    pass

def need(x,label):
    if not x:
        raise Open(label)

def read(slug,name,digest):
    p = Path(__file__).resolve().parent.parent/slug/name
    with p.open("rb") as f:
        b = f.read(32769)
    assert len(b) <= 32768 and sha256(b).hexdigest()==digest
    return b.decode("utf-8")

def inputs():
    rec = read(LP,"receipt.txt","59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d")
    assert rec.count("OPEN 3c01 original old/tenth/eleventh Chart guard unpaid")==1
    assert "clean geometric roots original lower paid / trace-zero excluded / total 35 35 36" in rec
    vals = [json.loads(line) for line in rec.splitlines() if line.startswith("{")]
    assert tuple(f["factor"] for f in vals)==PAID and [f["degree"] for f in vals]==[1,7,10,17]
    assert all(f["trace-zero excluded"] and not f["trace-infinity allowed"]
               and f["trace degree"]==2 for f in vals)
    s = read(CP,"replay.py","6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791")
    m = "\nclass Chart:"
    assert s.count(m)==1
    env = {}
    exec(compile(s.split(m,1)[0],"fixed coefficient field helpers only","exec"),env)
    s = read(MP,"replay.py","bce7f368c2c8be2e9e8f12c30d786c2496d8db994a95fe6cbd9eb63c255be3bf")
    a,b = "def inverse(a,b):\n","\ndef field_check("
    assert s.count(a)==s.count(b)==1
    eng = {"need":need,"combinations":combinations}
    exec(compile(s[s.index(a):s.index(b)],"verified typed compound rank helpers only","exec"),eng)
    return env,eng,vals

def test(E,G,v):
    n = v["degree"]
    fac = bytes.fromhex(v["factor"])
    q = E["Poly"].from_dict({(i,):a for i,a in enumerate(fac)},
                             (E["symbols"]("rbar"),),domain=E["GF"](61))
    need(q.degree()==n and q.is_monic and q.is_irreducible,"authenticated field")
    K = E["Ext"](q)
    one,zero,r = K.one,K.zero,K.generator
    def ev(s):
        u = zero
        for a in reversed(s):
            u = u*r+K(int(a))
        return u
    def field(w):
        if w=="-":
            return zero
        b = bytes.fromhex(w)
        assert 1<=len(b)<=n and all(a<61 for a in b) and b[-1]!=0
        return ev(b)
    assert ev(fac)==zero
    R,x = E["ring"]("x",K)
    def mp(name):
        return R.from_dict({(i,):field(w) for i,w in enumerate(v[name]) if w!="-"})
    t = K(7)
    Y0 = field(v["Y"])
    H,I,U,old,Theta,trace = [mp(name) for name in ("H","I","U","old","Theta","trace")]
    pg = E["pgcd"]
    need(H.degree()==5 and I.degree()==2 and U.degree()==4 and U[4,]==one
         and old.degree()==6 and old[6,]==one and old(Y0)==zero
         and pg(H,I).degree()==pg(I,U*old).degree()==0
         and pg(old,old.diff(x)*x*(x-2)).degree()==0,
         "received genuine lower degrees, pivots or six singleton shape")
    assert all(field(v[name])!=zero for name in ("d10","tenth-det"))

    # Reconstruct the fixed marker/trace normalization only, never the lower solve.
    compose,inv = G["compose"],G["inverse"]
    P = R.from_dict({(i,):K(a) for i,a in enumerate((1,43,24,7,1,46))})
    def d5(z):
        return 132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
    def psi(z):
        return 132*z**7/7-330*z**6/6+300*z**5/5-120*z**4/4+20*z**3/3-z**2/2
    yphys = x*t
    DD = d5(x)/132
    T0 = (x-1)*psi(x)
    need(P==-d5(yphys) and DD==compose(P,x/t).monic()
         and Theta==(x-one/t)*psi(yphys) and (Theta.degree()==8)
         and compose(Theta,x/t)*t==T0 and pg(P,Theta*(x-2)).degree()==0
         and pg(DD,T0*DD.diff(x)*(x-2*t)).degree()==0,
         "fixed true marker, primitive and filled inverses")
    cphys = ((1-x)**3*(x-2*t)*compose(H,x/t)*inv(T0,DD))%DD
    s = compose(cphys,1-x)
    s2,s3,s4 = [s.get((j,),zero) for j in (2,3,4)]
    tc = ((s2+5*s3/2+175*s4/44)/20,-(s3+5*s4/2)/8,s4/12)
    assert trace==R.from_dict({(i,):c for i,c in enumerate(tc) if c!=zero})
    need(trace.degree()==2 and tc[2]!=zero,"true quadratic trace leader")

    # Fixed coefficient C6*[X^2 - S X + m] and literal match minors.
    bI = inv(H,I)
    C6 = []
    for p in (x*x,-x,R.one):
        W = old*p
        A1 = W*bI%I
        c,r0 = divmod(W-H*A1,I)
        assert r0==0 and c.degree()<=6 and H*A1+I*c==W
        C6.append(c%P)
    HM = [-H%P,-(x*H)%P]
    Z0 = Theta*inv(x-2,P)%P
    assert ((x-2)*Z0-Theta)%P==0
    Y,rho = E["ring"]("rho",K)
    xi = (1-rho)/t
    def lift(c):
        return Y.from_dict({(0,):c}) if c!=zero else Y.zero
    B = [Y.zero for i in range(5)]
    for j in range(5):
        z = (Z0*x**j)%P
        a = sum((xi**(k-1-j)*lift(P.get((k,),zero)) for k in range(j+1,6)),Y.zero)
        B = [b-a*lift(z.get((i,),zero)) for i,b in enumerate(B)]
    assert all(b.degree()<=4 for b in B)
    gates = []
    for J in combinations(range(5),4):
        gg = []
        for c in C6:
            W = [[p.get((i,),zero) for p in (c,*HM)] for i in J]
            gg.append(sum((B[j]*lift((-1)**(i+3)*E["det"](
                [row for k,row in enumerate(W) if k!=i],one))
                for i,j in enumerate(J)),Y.zero))
        gates.append(gg)
    er = Y.from_dict({(i,):a for i,a in enumerate(tc) if a!=zero})
    dr = pg(er,er.diff(rho))
    finite,rem = divmod(er,dr)
    assert rem==0 and 1<=finite.degree()<=2
    finite = finite.monic()
    S,M = G["pair_ops"](U,K)
    return G["remaining_rank"](gates,S,M,K,rho,finite)

def main():
    E,G,vals = inputs()
    empty,open_ = 0,0
    for v in vals:
        n,f = v["degree"],v["factor"]
        try:
            rank = test(E,G,v)
        except Open as err:
            print("OPEN",f,str(err),flush=True)
            open_+=n
            continue
        done = rank[0]==rank[1]
        print("factor",f,"dimension",n,"finite-rank",rank,"infinity 0",
              "EMPTY" if done else "OPEN match",flush=True)
        empty+=n*int(done)
        open_+=n*int(not done)
    assert empty+open_==35
    print("geometric roots excluded/open of the 35 approved",empty,open_,flush=True)
    print("3c01, old-square drops and separated scales not tested",flush=True)

if __name__ == "__main__":
    main()
