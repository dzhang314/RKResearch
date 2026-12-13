"""One fixed F61 quadratic remainder read. No other input or prior veto."""
import ast
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys

PINS = {
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace-fixed-61-selector": {
        "SHA256SUMS": "c6e8e42e3747c2184951f7547eeb9dc74b5c250b880ea34e3fbb24f827ca56f5",
        "replay.py": "b175d4129378b4050707cb8f77d9065c8fe7fd95c241eaed7425590eeea640bf",
        "receipt.txt": "ca85b9c7f49ba28f30872cc9e43643f865f54e0149260eb93340f0ddb69b2052",
        "RESULT.sha256": "3fc37d17c6c8aec1c99cc4686231c46b1ecd908755fd870fd8076517cb9f2496"
    },
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-trace-quadratic-pair-projector": {
        "SHA256SUMS": "1198707819a7d6274d761ff4722039432d781a400d2f128fca28b3259743c48c",
        "README.md": "a2c0ce6c02ac32f84851b93a86e377d51696eb815e43d5f223b1004314d3be25"
    }
}
FIXTURE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace-fixed-61-selector"

def inputs():
    base = Path(__file__).resolve().parent.parent
    paid = {}
    for slug, files in PINS.items():
        paid[slug] = {}
        for name, pin in files.items():
            path = base / slug / name
            value = path.read_bytes()
            assert sha256(value).hexdigest() == pin
            paid[slug][name] = (path, value.decode("utf-8"))
    return paid[FIXTURE]

def forward(p, original):
    split = "\n    lam,_,k0,k1 = sol\n"
    assert original.count(split) == 1
    source = original.split(split,1)[0]
    # The inherited cap and one-input guards are used; the tail/trace are not.
    source += ("\n    return env,K,x,R,chart,H,I,P,Theta,Z,c0,c1,cs\n")
    G = {"__file__":str(p)}
    exec(compile(source,str(p),"exec"),G)
    try:
        return G["main"]()
    except G["Open"] as e:
        print("OPEN inherited paid forward input:", e)
        return None

def det3(M, ids):
    a,b,c = [M[j] for j in ids]
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def pair_rows(a,c,s,coeff,z):
    u0,u1,u2,u3=coeff
    return [[c,z,-u0*a],[-s,c,-u1*a],[a,-s,c-u2*a],[z,a,-s-u3*a]]

def main():
    ins = inputs()
    m = re.search(r"^exact y5/y6 5/2 175/44 S0 \[[^\]\n]+\] quadratic (\[[^\]\n]+\])$",
                  ins["receipt.txt"][1],re.M)
    assert m is not None
    ec = ast.literal_eval(m.group(1))
    assert ec == [55,43,31]
    d = forward(*ins["replay.py"])
    if d is None:
        return
    env,K,x,R,chart,H,I,P,Theta,Z,c0,c1,cs=d
    Y,y=env["ring"]("rho",K)
    e=Y.from_dict({(i,):K(c) for i,c in enumerate(ec)}).monic()
    assert e==y*y+25*y+49 and pow(31,30,61)==60
    d5 = 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    assert d5%e==9+55*y
    cf=lambda f,i:f.get((i,),K.zero)

    # Fixed 4-row original span pivot; only the quotient values are built.
    W=[[cf(v%P,i) for v in (c0,c1,-H,-x*H)] for i in range(5)]
    J=next((J for J in combinations(range(5),4)
            if env["det"]([W[i] for i in J],K.one)!=K.zero),None)
    if J is None:
        print("OPEN fixed rank-four pivot not paid")
        return
    pivot=[W[i] for i in J]
    invcols=[env["solve"](pivot,[K(int(i==j)) for i in range(4)],K.one)
             for j in range(4)]
    assert all(v is not None for v in invcols)
    xx=(1-y)/chart.t
    xp=[xx**i%e for i in range(6)]
    B=[Y.zero for i in range(5)]
    # -Z*(P(X)-P(xx))/(X-xx). Literal polynomial difference, no division.
    for j in range(5):
        wj=(Z*x**j)%P
        factor=sum((cf(P,k)*xp[k-1-j] for k in range(j+1,6)),Y.zero)%e
        B=[(z-factor*cf(wj,i))%e for i,z in enumerate(B)]
    n=[sum((invcols[c][i]*B[row] for c,row in enumerate(J)),Y.zero)%e
       for i in range(4)]
    left=[sum((a*b for a,b in zip(row,n)),Y.zero)%e for row in W]
    assert all(left[j]==B[j] for j in J)
    other=next(i for i in range(5) if i not in J)
    match=(B[other]-left[other])%e
    Pxx=sum((cf(P,i)*xp[i] for i in range(6)),Y.zero)%e
    assert env["pgcd"](Pxx,e).degree()==0
    for i in range(5):
        XB=sum((z*cf(x**(j+1)%P,i) for j,z in enumerate(B)),Y.zero)%e
        assert (XB-xx*B[i]-Pxx*cf(Z,i))%e==0

    u,v,w=cs[0]
    assert (u,v,w)==(K(2),K(16),K.zero)
    Sh=-(u*n[0]+w*n[1])/v%e
    ucoeff=[cf(chart.U,i) for i in range(4)]
    R4=pair_rows(n[0],n[1],Sh,ucoeff,Y.zero)
    ids=((0,2,3),(1,2,3),(0,1,2))

    # Formal triangular identities; no specialization of actual n0 is inferred.
    S,bb,ss=env["ring"]("bb,ss",K)
    ghost=pair_rows(S.zero,bb,ss,ucoeff,S.zero)
    assert [det3(ghost,i) for i in ids]==[bb*ss**2,-ss**3,bb**3]
    zero_test=pair_rows(Y.zero,n[1],-w*n[1]/v,ucoeff,Y.zero)
    assert [det3(zero_test,i)%e for i in ids]==[Y.zero,Y.zero,n[1]**3%e]

    remainders=[match]+[det3(R4,i)%e for i in ids]
    norms=[]
    for f in remainders:
        g=(y*f)%e
        z=cf(f,0)*cf(g,1)-cf(f,1)*cf(g,0)
        a,b=cf(f,0),cf(f,1)
        assert z==a*a-25*a*b+49*b*b
        norms.append(int(z))
    labels=("match","D023","D123","D012")
    print("fixed e", [int(cf(e,i)) for i in range(3)], "pivot rows",J,
          "n0", [int(cf(n[0],i)) for i in range(2)])
    print("formal n0=0", ("n1*S_h^2","-S_h^3","n1^3"),
          "fixed w=0", ("0","0","n1^3"))
    print("remainders", dict(zip(labels,[[int(cf(f,i)) for i in range(2)] for f in remainders])))
    print("norms", dict(zip(labels,norms)))
    first=next((q for q,z in zip(labels,norms) if z!=0),None)
    if first is None:
        print("OPEN unexpected all-zero norms at the fixed proof fixture")
        return
    print("first nonzero",first)

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("one fixed selector; no arguments")
    main()
