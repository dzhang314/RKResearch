#!/usr/bin/env python3
"""One simple good degree-five residue factor and its actual fifth companion."""

import ast
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, lcm, prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly

P = 19
PARAM_DEG = 5
REL = P**PARAM_DEG
MAX_SPLIT = 60
MAX_ROLES = 420
STRUCTURAL = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
CENSUS = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census"
PILOT = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot"
TWO = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight"
CMP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
PINS = {
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm": "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot": "0822a5d028edab2b61b6c90a6b020fc99cdfd4dd5d2d7e497113aee9748aee3d",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census": "5a443fa4f41f68314910e7464bd6e2c6d12e2950afb4ee4764c165cf5598112a",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division": "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb"
}
APPROVED_NORM_STDOUT = "6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
APPROVED_CENSUS_STDOUT = "82c60d09e2e2f18d92e34c8855f8aa53b13a45a8ee3289a9024c8b9532ded619"
UNSCALED_NORM = "823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"
MONIC_NORM = "77e706520a93a229a267d4202301bf811c579db7e86633954220388251fc9e9d"
PILOT_SRC = "fa3d1f8d4392cb5a383f03fb3fe25931118da55aac2e2ed2e19989e57efcb6d1"
TWO_SRC = "d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
CMP_SRC = "a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"


def sha(raw):
    return sha256(raw).hexdigest()


def jtext(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def only(lines,prefix):
    row, = [row[len(prefix):] for row in lines if row.startswith(prefix)]
    return json.loads(row)


def fix_definitions(folder, name, digest, names):
    data = (folder/name).read_bytes()
    assert sha(data) == digest
    nodes = [node for node in ast.parse(data).body
             if isinstance(node,ast.FunctionDef) and node.name in names]
    assert len(nodes) == len(names) and {n.name for n in nodes} == set(names)
    scope = {"P":P,"comb":comb}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(folder/name),"exec"),scope)
    return scope


def checked_inputs():
    here = Path(__file__).resolve().parent
    pintext = (here/"PINNED.tsv").read_text().splitlines()
    assert len(pintext) == len(PINS)+1 and pintext[0] == "packet\tmanifest_sha256"
    assert dict(row.split("\t") for row in pintext[1:]) == PINS
    roots = tuple(Path(s).resolve() for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    parents = {n:next(b/n for b in roots if (b/n/"SHA256SUMS").is_file()
                     and sha((b/n/"SHA256SUMS").read_bytes()) == want) for n,want in PINS.items()}
    b = (parents[STRUCTURAL]/"expected.txt").read_bytes()
    m = (parents[CENSUS]/"expected.txt").read_bytes()
    assert sha(b) == APPROVED_NORM_STDOUT and sha(m) == APPROVED_CENSUS_STDOUT
    assert (parents[STRUCTURAL]/"expected.stderr").read_bytes() == b""
    assert (parents[CENSUS]/"expected.stderr").read_bytes() == b""
    s = b.decode("ascii").splitlines()
    c = m.decode("ascii").splitlines()
    deg5 = [json.loads(row[14:]) for row in c if row.startswith("degree census ")]
    assert [r for r in deg5 if r[2]==PARAM_DEG] == [["good",1,5,1]]
    assert only(c,"Multiplicity-weighted degrees ") == {
        "simple-good":4788,"repeated-good":720,"clock-bad":852,
    }
    co = only(s,"coefficients ")
    c0 = only(s,"C0 coefficients ")
    disc = only(s,"monic-hull discriminant coefficients ")
    assert only(s,"exact quotient ") == {
        "degree":6360,"leader":18,"constant":10,"sha256":UNSCALED_NORM,"monic_sha256":MONIC_NORM,
    }
    assert len(co) == 6361 and co[-1] == 18 and co[0] == 10
    assert all(type(z) is int and 0<=z<P for z in co) and sha(jtext(co).encode("ascii")) == UNSCALED_NORM
    n = [z*pow(co[-1],-1,P)%P for z in co]
    assert n[-1] == 1 and sha(jtext(n).encode("ascii")) == MONIC_NORM
    assert c0 == [5,17] and disc == [7,10,5,4,17,3,0,0,17,3,2,4,6]
    g = fix_definitions(parents[CMP],"replay.py",CMP_SRC,("legendre","jacobi"))
    j7,j6 = g["jacobi"](7),g["jacobi"](6)
    assert (len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0]) == (8,7,6435,1716,-8,7)
    two = fix_definitions(parents[TWO],"preflight.py",TWO_SRC,
                          ("integrate","multiplied","homogeneous","normalized","sylvester"))
    fifth = fix_definitions(parents[PILOT],"pilot.py",PILOT_SRC,
                            ("product_polys","primitive","cleared_omegas","companion_polynomial",
                             "standard_fifth","direct_fifth"))
    return nmod_poly(n,P),nmod_poly(c0,P),nmod_poly(disc,P),j7,j6,two,fifth


def exact_div(a,b):
    q,r = divmod(a,b)
    assert not r
    return q


def isolate_degree5(n,c0,disc):
    x = nmod_poly([0,1],P)
    d = n.gcd(n.derivative())
    w = exact_div(n,d)
    simple = exact_div(w,w.gcd(d))
    good = exact_div(simple,simple.gcd(c0*disc))
    assert good.degree() == 4788 and good.gcd(c0*disc).degree() == 0
    assert good.gcd(good.derivative()).degree() == 0
    z = pow(x,P,good)
    first = good.gcd(z-x)
    for _ in range(4):
        z = pow(z,P,good)
    f = exact_div(good.gcd(z-x),first)
    assert f.degree() == PARAM_DEG and f.leading_coefficient() == 1
    reduced_x = x%f
    # The 19^5 step already holds by the exact divisibility above.
    # Exclude its only possible proper divisor of the degree explicitly.
    assert z%f == reduced_x and f.gcd(pow(reduced_x,P,f)-reduced_x).degree() == 0
    assert not n%f and d.gcd(f).degree() == 0
    return [int(f[i]) for i in range(PARAM_DEG+1)]


def key(a):
    return tuple(int(v) for v in a.to_list())


def split_one(f,j7,j6):
    B = fmpz_mod_poly_ctx(P)
    E = fq_default_ctx(modulus=B(f),var="u",fq_type="FQ_NMOD")
    S = fq_default_poly_ctx(E)
    t0 = E.gen()
    assert S(f)(t0) == 0
    first = S(j7)+S(j6)*t0
    assert first.degree()==7 and first[0]!=0 and first.gcd(first.derivative()).degree()==0
    lead,fac = first.factor()
    assert all(g.degree()>=1 and e==1 for g,e in fac)
    shape = tuple(sorted(g.degree() for g,e in fac))
    assert sum(shape)==7 and first==prod((g for g,e in fac),start=S([lead]))
    m = lcm(*shape)
    assert 1 <= m <= 12 and m*PARAM_DEG <= MAX_SPLIT
    F = fq_default_ctx(P,PARAM_DEG*m,var="z",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(F)
    tf = R(f).roots()
    assert len(tf)==PARAM_DEG and all(mul==1 for _,mul in tf)
    t = min((z for z,_ in tf),key=key)
    assert {key(t**(P**i)) for i in range(PARAM_DEG)} == {key(z) for z,_ in tf}
    W = R(j7)+R(j6)*t
    assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0 and W.gcd(R(j6)).degree()==0
    roots = W.roots()
    assert len(roots)==7 and all(v!=0 and mult==1 for v,mult in roots)
    nodes = tuple(sorted((v for v,_ in roots),key=key))
    assert len(set(map(key,nodes)))==7
    X = R.gen()
    assert W == prod((X-v for v in nodes),start=R([W[7]]))
    locate = {key(s):i for i,s in enumerate(nodes)}
    move = tuple(locate[key(s**REL)] for s in nodes)
    assert tuple(sorted(move)) == tuple(range(7))
    remaining = set(range(7))
    act = []
    while remaining:
        i = min(remaining)
        j,count = i,0
        while j in remaining:
            remaining.remove(j)
            count += 1
            j = move[j]
        assert j == i and count >= 1
        act.append(count)
    assert tuple(sorted(act)) == shape
    return F,R,t,W,nodes,move,shape,PARAM_DEG*m


def role_digest(M,F,g,at_infty):
    return M.degree(),F.degree(),None if g.is_zero() else g.degree(),bool(at_infty)


def projective_roles(F,R,nodes,eng):
    count = 0
    candidates = []
    hist = Counter()
    for ir,r in enumerate(nodes):
        for iu,u in enumerate(nodes):
            if ir==iu:
                continue
            for ia,ib in combinations((i for i in range(7) if i not in (ir,iu)),2):
                a,b = nodes[ia],nodes[ib]
                role = (ir,iu,ia,ib)
                early = (a,b,u)
                M,Q,guard = eng["homogeneous"](R,early,r)
                assert max(M.degree(),Q.degree()) <= 3
                g = R([0]) if M.is_zero() and Q.is_zero() else M.gcd(Q)
                at_infty = max(M.degree(),Q.degree()) < 3
                bad = g.is_zero() or g.degree()>0 or at_infty
                assert (eng["sylvester"](M,Q,F)==0) == bad
                hist[role_digest(M,Q,g,at_infty)] += 1
                count += 1
                if bad:
                    candidates.append((role,M,Q,guard,g,at_infty))
    assert count==MAX_ROLES and sum(hist.values())==MAX_ROLES
    print("padded pair census " + jtext(
        {"roles":count,"residual_roles":len(candidates),
         "degrees":[(r,n) for r,n in sorted(hist.items(),key=repr)]}),flush=True)
    assert len(candidates)==1
    return candidates[0]


def eval_fifth(F,R,t,W,nodes,move,eng,fifth,j6,entry):
    role,M,Q,guard,g,at_inf = entry
    ir,iu,ia,ib = role
    r,u,a,b = (nodes[i] for i in role)
    early = (a,b,u)
    assert move[ir]==ir and move[iu]==iu and {move[ia],move[ib]}=={ia,ib}
    assert not g.is_zero() and (g.degree(),at_inf) in ((1,False),(0,True))
    other = tuple(nodes[i] for i in range(7) if i not in role)
    assert len(other)==3
    M_,Q_,guard_,ms,fs,gs = eng["normalized"](R,early,r)
    assert all(x!=0 for x in (ms,fs,gs))
    assert M_==M*ms and Q_==Q*fs and guard_==guard*gs
    V = R.gen()*R(j6)
    K = fifth["standard_fifth"](R,W,early,r,V)
    K2,parts = fifth["direct_fifth"](R,early,r,V,other)
    assert K==K2 and K==prod(parts,start=R([1])) and K.degree()<=3
    which = "infinity" if at_inf else "finite"
    if at_inf:
        v = K[3] if K.degree()==3 else F(0)
        vv = prod((k[1] if k.degree()==1 else F(0) for k in parts),start=F(1))
        guard_zero = None
        D = None
    else:
        assert g.degree()==1 and g[1]!=0
        D = -g[0]/g[1]
        assert M(D)==0 and Q(D)==0
        v = K(D)
        vv = prod((k(D) for k in parts),start=F(1))
        guard_zero = guard(D)==0
    assert v==vv
    survives = v==0
    info={"chart":which,"M_degree":M.degree(),"F_degree":Q.degree(),"K_degree":K.degree(),
          "finite_pair_gcd":g.degree(),"guard_identically_zero":guard.is_zero(),
          "finite_guard_zero":guard_zero,"fifth_map_nonzero":not survives,"survives":survives}
    print("single projective point " + jtext(info),flush=True)
    if survives:
        def coef(g):
            return [key(g[i]) for i in range(g.degree()+1)]
        p = F.modulus()
        print("complete residual " + jtext(
            {"field_modulus":[int(p[i]) for i in range(p.degree()+1)],
             "theta":key(t),"role":[key(nodes[i]) for i in role],
             "omitted":[key(x) for x in other],"D":None if D is None else key(D),
             "M":coef(M),"F":coef(Q),"K":coef(K),"guard":coef(guard)}))
        print("One residue role survives these necessary tests; no parameter exclusion.")
    else:
        print("This single degree-five parameter residue factor has no projective common point.")
    print("No other parameter factor, coalescent fiber, or unrestricted stage bound was tested.")


def main():
    n,c0,disc,j7,j6,eng,fifth = checked_inputs()
    f = isolate_degree5(n,c0,disc)
    print("one simple-good degree-five factor " + jtext(f),flush=True)
    F,R,t,W,nodes,move,shape,absolute = split_one(f,j7,j6)
    print("septic hull " + jtext({"relative_degrees":shape,"absolute_split_degree":absolute}),flush=True)
    entry = projective_roles(F,R,nodes,eng)
    eval_fifth(F,R,t,W,nodes,move,eng,fifth,j6,entry)


if __name__ == "__main__":
    assert argv[1:] == []
    main()
