#!/usr/bin/env python3
"""One repeated-good f11: a gated pair scan and a receipt-gated first jet."""

import ast
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly

P, PARAM_DEG, ABS_DEG = 19, 11, 66
Q = P**PARAM_DEG
PREFIX = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
F11 = PREFIX + "guarded-norm-p19-repeated-good-f11-type-preflight"
TWO = PREFIX + "two-cubic-resultant-p19-preflight"
PINS = {
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-type-preflight": "fb8dc722593ecfe3a63b2968713b28bc1432d45b508a7cc04da4e6c9615e14e8",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
F11_OUT = "8b758340abef5d64dae976210636558834e59fbcf7975a31331db3d0543c5da5"
F11_SOURCE = "8fdd937f63fa4cded7d2bd98f3616bb3b47f2edbc42c77a3fcd3d44271e50ea7"
TWO_SOURCE = "d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
F11_POLY = "addd1bd916bdbe9fb5659661b73acceee59c6c14dfc1c64c9d0f0964a3a362e9"
OTHER_POLY = "2b4cbd8a4dd03d860eebb900acee2749e84b35db44336e1faa037a2bd810de0b"
UNTOUCHED = "2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91"
RETAINED = "61e30c1d9e50b1b9f2d50fe8acf36dbd76f3348ad566f3fec2df2ccfd51ddc67"
SEPTIC = "bf1a984991690f3ab5bddf26e19f741d9ff8880d59d88d5ddf9e555f0818d3c1"
FACTORS = "b259deaf347d26fa210124c0a37c8c0b1a745da4dae4387ab8889085ef1121df"
FROB = [0,1,3,2,5,6,4]
ORBIT_COUNTS = {1:2, 2:5, 3:26, 6:55}
ONE_GROUND = nmod_poly([1],P)


def sha(b):
    return sha256(b).hexdigest()


def js(a):
    return json.dumps(a,ensure_ascii=True,separators=(",",":"))


def hs(a):
    return sha(js(a).encode("ascii"))


def report(label,a):
    print(label+" "+js(a),flush=True)


def only(lines,label):
    item,=[s[len(label):] for s in lines if s.startswith(label)]
    return json.loads(item)


def require(condition,where,data=None):
    if not condition:
        raise ValueError((where,data))


def ground_array(a,degree=None):
    require(type(a) is list and all(type(v) is int and 0<=v<P for v in a),"ground coefficient")
    if degree is not None:
        require(len(a)==degree+1 and a[-1]==1,"monic degree",degree)
    return nmod_poly(a,P)


def extensions_array(e,n):
    a=[int(x) for x in e.to_list()]
    require(len(a)<=n and all(0<=v<P for v in a),"field coefficient")
    return a+[0]*(n-len(a))


def e_eval(a,z,E,n):
    require(type(a) is list and len(a)==n and all(type(x) is int and 0<=x<P for x in a),
            "invalid extension coordinate",n)
    y=E(0)
    for c in reversed(a):
        y=y*z+E(c)
    return y


def field_poly(a,z,E,R,n):
    require(type(a) is list,"field polynomial shape")
    return R([e_eval(c,z,E,n) for c in a]) if a else R.zero()


def full_coeff(g,n):
    return [extensions_array(g[j],n) for j in range(g.degree()+1)]


def coef(g,i,E):
    return g[i] if i<=g.degree() else E(0)


def pad(g,E,n,degree):
    require(g.degree()<=degree,"degree cap",degree)
    return [extensions_array(coef(g,j,E),n) for j in range(degree+1)]


def exact_div(a,b):
    c,r=divmod(a,b)
    require(r.is_zero() and c*b==a,"exact field division")
    return c


def loads_funcs(folder,filename,digest,names):
    data=(folder/filename).read_bytes()
    require(sha(data)==digest,"pinned formula source",filename)
    fs=[v for v in ast.parse(data).body if isinstance(v,ast.FunctionDef) and v.name in names]
    require(len(fs)==len(names) and {f.name for f in fs}==set(names),"pinned formula ingress",names)
    scope={"P":P,"comb":comb}
    exec(compile(ast.Module(body=fs,type_ignores=[]),str(folder/filename),"exec"),scope)
    return scope


def checked_inputs():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    require(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"pin header")
    require(dict(row.split("\t") for row in rows[1:])==PINS,"pin rows")
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dirs={name:next(root/name for root in roots if (root/name/"SHA256SUMS").is_file()
                    and sha((root/name/"SHA256SUMS").read_bytes())==digest)
          for name,digest in PINS.items()}
    raw=(dirs[F11]/"expected.txt").read_bytes()
    require(sha(raw)==F11_OUT and (dirs[F11]/"expected.stderr").read_bytes()==b"",
            "pinned f11 receipt")
    lines=raw.decode("ascii").splitlines()
    polys=[json.loads(s[11:]) for s in lines if s.startswith("polynomial ")]
    specs=[(11,F11_POLY),(109,OTHER_POLY),(666,UNTOUCHED),(732,RETAINED)]
    require(len(polys)==4 and [(x["degree"],x["coefficients_sha256"]) for x in polys]==specs,
            "pinned f11 polynomial ledger")
    arrays=[r["coefficients"] for r in polys]
    require([hs(a) for a in arrays]==[b for _,b in specs],"f11 polynomial coefficients")
    f11,other,old,all_= [ground_array(a,d) for a,(d,_) in zip(arrays,specs)]
    C=ground_array([7,1],1)
    require(other**6*C**12==old and old*f11**6==all_ and old.gcd(f11)==ONE_GROUND,
            "untouched and full complement reconstruction")
    require(only(lines,"selection ")=={"selected_mass":66,"other_mass":666,
                                      "full_retained_mass":732,"removed_mass":0},
            "previous selected mass")
    wb=only(lines,"septic ")
    fac=only(lines,"factors ")
    require(wb["base_degree"]==PARAM_DEG and wb["coefficients_sha256"]==SEPTIC and
            hs(wb["coefficients"])==SEPTIC,"fixed septic bytes")
    require(fac["relative_degrees"]==[1,1,2,3] and fac["factors_sha256"]==FACTORS and
            hs(fac["factors"])==FACTORS and fac["constructed_hull_splitting_extensions"]==0,
            "fixed relative factors")
    gen=loads_funcs(dirs[F11],"preflight11.py",F11_SOURCE,("legendre","jacobi"))
    j7,j6=gen["jacobi"](7),gen["jacobi"](6)
    require((len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7),"Jacobi units")
    form=loads_funcs(dirs[TWO],"preflight.py",TWO_SOURCE,
                    ("integrate","multiplied","homogeneous"))["homogeneous"]
    return {"f11":arrays[0],"septic":wb["coefficients"],"factors":fac["factors"],
            "j7":j7,"j6":j6,"form":form}


def get_field(mod,deg,var):
    ground_array(mod,deg)
    B=fmpz_mod_poly_ctx(P)
    E=fq_default_ctx(modulus=B(mod),var=var,fq_type="FQ_NMOD")
    require(E.degree()==deg and int(E.order())==P**deg,"field degree",deg)
    return E,fq_default_poly_ctx(E)


def linear_root(f,R):
    require(f.degree()==1 and f.is_monic(),"linear embedding gcd degree",f.degree())
    a=-f[0]
    require(f(a)==R.base_field()(0),"linear root certificate")
    return a


def cert_model(data,E,R,t,labels):
    z=R.gen()
    require(R(data["f11"])(t)==E(0) and t**Q==t and t**P!=t,"parameter subfield")
    W=field_poly(data["septic"],t,E,R,PARAM_DEG)
    check=(R(data["j7"])+R(data["j6"])*t)*E(pow(6435,-1,P))
    require(W==check and W.degree()==7 and W.is_monic(),"true monic hull")
    cert=[field_poly(a,t,E,R,PARAM_DEG) for a in data["factors"]]
    require([v.degree() for v in cert]==[1,1,2,3] and prod(cert,start=R.one())==W,
            "relative factor certificate")
    require(len(labels)==7 and len({tuple(extensions_array(w,ABS_DEG)) for w in labels})==7
            and all(w!=E(0) for w in labels),"distinct nonzero actual clock slots")
    require(all(W(w)==E(0) for w in labels) and prod((z-w for w in labels),start=R.one())==W,
            "septic split certificate")
    require(all(w**Q==labels[FROB[i]] for i,w in enumerate(labels)),"proved q-Frobenius permutation")
    require(cert[0](labels[0])==E(0) and cert[1](labels[1])==E(0)
            and all(cert[2](labels[i])==E(0) for i in (2,3))
            and all(cert[3](labels[i])==E(0) for i in (4,5,6)),
            "relative factor labels")
    return W


def deterministic_model(data):
    k,S=get_field(data["f11"],PARAM_DEG,"t")
    kt=k.gen()
    g1,g1b,g2,g3=[field_poly(a,kt,k,S,PARAM_DEG) for a in data["factors"]]
    W=field_poly(data["septic"],kt,k,S,PARAM_DEG)
    require(all(f.is_monic() for f in (g1,g1b,g2,g3))
            and [f.degree() for f in (g1,g1b,g2,g3)]==[1,1,2,3] and g1*g1b*g2*g3==W,
            "pinned relative factor reconstruction")
    Z=S.gen()
    A,B=g2[1],g2[0]
    U,V=S.zero(),S.zero()
    for i in range(3,-1,-1):
        U,V=Z*U+V*B+g3[i],Z*V-U+V*A
    P0=U*U-(U*V)*A+(V*V)*B
    require(P0.degree()==6 and P0.is_monic(),"relative norm degree")
    shift=int(all(P0[i]**P==P0[i] for i in range(7)))
    F=P0.compose(Z-kt) if shift else P0
    require(F.degree()==6 and F.is_monic()
            and any(F[i]**P!=F[i] for i in range(7)),"absolute norm shift")
    cs=[F[i] for i in range(7)]
    norm=S.one()
    nxt=cs[:]
    for _ in range(PARAM_DEG):
        norm*=S(nxt)
        nxt=[x**P for x in nxt]
    require(nxt==cs and norm.degree()==ABS_DEG and norm.is_monic(),"coefficient norm")
    absolute=[]
    for i in range(ABS_DEG+1):
        b=extensions_array(norm[i],PARAM_DEG)
        require(not any(b[1:]) and norm[i]**P==norm[i],"norm descent",i)
        absolute.append(b[0])
    mod=ground_array(absolute,ABS_DEG)
    x=nmod_poly([0,1],P)
    y=x
    for j in range(1,ABS_DEG+1):
        y=pow(y,P,mod)
        if j in (6,22,33):
            require(mod.gcd(y-x)==ONE_GROUND,"absolute irreducibility gcd",j)
    require(y==x,"absolute irreducibility final power")
    E,R=get_field(absolute,ABS_DEG,"z")
    z=E.gen()
    # Recover t by one linear gcd instead of finding all roots of f11.
    rel=[extensions_array(xc,PARAM_DEG) for xc in cs]
    q=[E(0)]*PARAM_DEG
    zpow=E(1)
    for row in rel:
        for j,c in enumerate(row):
            if c:
                q[j]=q[j]+zpow*E(c)
        zpow*=z
    t=linear_root(R(data["f11"]).gcd(R(q)),R)
    require(field_poly(rel,t,E,R,PARAM_DEG)(z)==E(0),"relative root under recovered t")
    f1,f1b,f2,f3=[field_poly(a,t,E,R,PARAM_DEG) for a in data["factors"]]
    x=R.gen()
    a=linear_root(f2.gcd(f3.compose(R([z-E(shift)*t])-x)),R)
    b=z-E(shift)*t-a
    labels=[linear_root(f1,R),linear_root(f1b,R),a,a**Q,b,b**Q,(b**Q)**Q]
    cert_model(data,E,R,t,labels)
    record={"modulus":absolute,"modulus_sha256":hs(absolute),"relative":rel,
            "shift":shift,"parameter":extensions_array(t,ABS_DEG),
            "clocks":[extensions_array(w,ABS_DEG) for w in labels],"frobenius":FROB}
    return E,R,t,labels,record


def all_orbits():
    roles={(r,u,a,b) for r in range(7) for u in range(7) if r!=u
           for a,b in combinations((i for i in range(7) if i not in (r,u)),2)}
    require(len(roles)==420,"literal role count")
    keep=set(roles)
    out=[]
    while keep:
        seed=min(keep)
        seen=[]
        x=seed
        while x not in seen:
            require(x in keep,"partial or overlapping orbit",x)
            seen.append(x)
            r,u,a,b=x
            a,b=sorted((FROB[a],FROB[b]))
            x=(FROB[r],FROB[u],a,b)
        require(x==seed,"orbit closure",seed)
        out.append((seed,tuple(sorted(seen))))
        keep.difference_update(seen)
    require(Counter(len(o) for _,o in out)==ORBIT_COUNTS and len(out)==88 and
            set(i for _,o in out for i in o)==roles,"orbit coverage")
    return out


def syl_rows(M,F,E):
    a=[coef(M,i,E) for i in range(3,-1,-1)]
    b=[coef(F,i,E) for i in range(3,-1,-1)]
    z=E(0)
    return [[z]*i+c+[z]*(2-i) for c in (a,b) for i in range(3)]


def rank_det(matrix,E):
    A=[list(row) for row in matrix]
    rank,det=0,E(1)
    for j in range(6):
        p=next((i for i in range(rank,6) if A[i][j]!=E(0)),None)
        if p is None:
            continue
        if p!=rank:
            A[rank],A[p]=A[p],A[rank]
            det=-det
        v=A[rank][j]
        det*=v
        for i in range(rank+1,6):
            if A[i][j]==E(0):
                continue
            f=A[i][j]/v
            for k in range(j+1,6):
                A[i][k]-=f*A[rank][k]
            A[i][j]=E(0)
        rank+=1
    return rank,det if rank==6 else E(0)


def pair(data,E,R,labels,role,orbit):
    r,u,a,b=(labels[i] for i in role)
    M,F,G=data["form"](R,(a,b,u),r)
    require(M.degree()<=3 and F.degree()<=3 and G.degree()<=6,"padded polynomial degrees",role)
    mat=syl_rows(M,F,E)
    rank,det=rank_det(mat,E)
    both=M.is_zero() and F.is_zero()
    finite=R.zero() if both else M.gcd(F)
    atinf=coef(M,3,E)==E(0) and coef(F,3,E)==E(0)
    if both:
        require(rank==0 and atinf,"both-zero scope",role)
        ip=None
    else:
        ip=min(3-v.degree() for v in (M,F) if not v.is_zero())
        require(finite.is_monic() and ip>=0 and atinf==(ip>0) and rank==6-finite.degree()-ip,
                "pair gcd / corank crosscheck",role)
    require((det==E(0))==(both or finite.degree()>0 or atinf),"projective determinant",role)
    out=None
    if rank<6:
        if both:
            rad,bad,unit=None,None,None
        else:
            rad=exact_div(finite,finite.gcd(finite.derivative()))
            bad=rad.gcd(G)
            unit=exact_div(rad,bad)
            require(rad.is_monic() and bad.is_monic() and unit.is_monic()
                    and rad.gcd(rad.derivative()).is_one() and unit.gcd(G).is_one(),
                    "guard partition",role)
        out={"representative":list(role),"orbit":[list(x) for x in orbit],"length":len(orbit),
             "rank":rank,"corank":6-rank,"M":pad(M,E,ABS_DEG,3),"F":pad(F,E,ABS_DEG,3),
             "guard":full_coeff(G,ABS_DEG),"finite_gcd":full_coeff(finite,ABS_DEG),
             "all_projective":both,"infinity":atinf,"infinity_multiplicity":ip,
             "finite_radical":None if both else full_coeff(rad,ABS_DEG),
             "finite_guard_zero":None if both else full_coeff(bad,ABS_DEG),
             "finite_guard_unit":None if both else full_coeff(unit,ABS_DEG)}
    return rank,det,out,M,F


def check_cap(records):
    lengths=sum(r["length"] for r in records)
    priced=sum(r["length"]*r["corank"] for r in records)
    require(lengths<=6 and priced<=6,"multiplicity-six cap, retain diagnostics",(lengths,priced))
    return lengths,priced


def carry():
    return {"selected_factor_sha256":F11_POLY,"selected_mass":66,
            "untested_complement_sha256":UNTOUCHED,"untested_complement_degree":666,
            "full_retained_sha256":RETAINED,"full_retained_degree":732,"removed_mass":0}


def run_pairs(data):
    E,R,t,labels,model=deterministic_model(data)
    report("field",model)
    orbits=all_orbits()
    hist=Counter()
    residual=[]
    for role,orbit in orbits:
        rank,_,record,_,_=pair(data,E,R,labels,role,orbit)
        hist[(len(orbit),rank)]+=1
        if record is not None:
            # Store partial diagnostics before checking any inconsistent mass.
            report("pair survivor",record)
            residual.append(record)
            check_cap(residual)
    lengths,priced=check_cap(residual)
    require(2<=lengths<=6 and sum(hist.values())==88,"complete multiple role budget",lengths)
    report("pair certification",{"coverage_sha256":hs(orbits),"orbit_counts":[[i,ORBIT_COUNTS[i]]
                             for i in sorted(ORBIT_COUNTS)],"representatives":88,"roles":420,
                             "rank_histogram":[[i,j,n] for (i,j),n in sorted(hist.items())],
                             "vanishing_individual_roles":lengths,"corank_cost":priced,
                             "survivor_records_sha256":hs(residual)})
    report("retained support",carry())
    print("No clock-bad component, fifth test, lift, or parameter exclusion evaluated.")

def manifest_receipt(here,manifest_sha,stdout_sha):
    def is_digest(h):
        return type(h) is str and len(h)==64 and all(c in "0123456789abcdef" for c in h)
    require(is_digest(manifest_sha) and is_digest(stdout_sha),"pair receipt expected SHA")
    body=(here/"SHA256SUMS").read_bytes()
    require(sha(body)==manifest_sha,"separate approved pair receipt manifest")
    names=set()
    for line in body.decode("ascii").splitlines():
        expected,name=line.split(maxsplit=1)
        require(Path(name).name==name and name not in names and is_digest(expected),
                "pair receipt entry",name)
        require(sha((here/name).read_bytes())==expected,"pair receipt entry hash",name)
        names.add(name)
    require({"expected.txt","expected.stderr","pairs.py","pairs.sh","jets.sh","PINNED.tsv"}<=names,
            "source draft has no pinned pair receipt")
    raw=(here/"expected.txt").read_bytes()
    require(sha(raw)==stdout_sha and (here/"expected.stderr").read_bytes()==b"",
            "approved literal pair stdout/stderr")
    return raw.decode("ascii").splitlines()


def load_model(data,record):
    require(record["frobenius"]==FROB and record["shift"] in (0,1) and
            hs(record["modulus"])==record["modulus_sha256"],"saved field identity")
    E,R=get_field(record["modulus"],ABS_DEG,"z")
    z=E.gen()
    t=e_eval(record["parameter"],z,E,ABS_DEG)
    labels=[e_eval(a,z,E,ABS_DEG) for a in record["clocks"]]
    cert_model(data,E,R,t,labels)
    P6=field_poly(record["relative"],t,E,R,PARAM_DEG)
    require(P6.degree()==6 and P6.is_monic() and P6(z)==E(0)
            and z==labels[2]+labels[4]+E(record["shift"])*t,"saved embedding identity")
    return E,R,t,labels


class Dual:
    def __init__(self,E,v,d):
        self.E,self.v,self.d=E,v,d

    def coerce(self,other):
        if isinstance(other,Dual):
            return other
        return Dual(self.E,self.E(other),self.E(0))

    def __add__(self,other):
        other=self.coerce(other)
        return Dual(self.E,self.v+other.v,self.d+other.d)

    __radd__=__add__

    def __neg__(self):
        return Dual(self.E,-self.v,-self.d)

    def __sub__(self,other):
        return self+(-self.coerce(other))

    def __rsub__(self,other):
        return self.coerce(other)+(-self)

    def __mul__(self,other):
        other=self.coerce(other)
        return Dual(self.E,self.v*other.v,self.v*other.d+self.d*other.v)

    __rmul__=__mul__

    def __pow__(self,n):
        require(type(n) is int and 0<=n<=3,"only small polynomial powers in jet")
        out=Dual(self.E,self.E(1),self.E(0))
        for _ in range(n):
            out=out*self
        return out


class DiagonalValue:
    def __init__(self,value):
        self.value=value

    def gen(self):
        return self.value


def interpolate4(R,E,values):
    X=R.gen()
    total=R.zero()
    require(len(values)==4,"interpolation samples")
    for i,v in enumerate(values):
        product=prod((X-E(j) for j in range(4) if i!=j),start=R.one())
        scalar=E(pow(prod(i-j for j in range(4) if i!=j),-1,P))
        total+=product*(v*scalar)
    require(total.degree()<=3 and all(total(E(i))==v for i,v in enumerate(values)),
            "exact interpolation certificate")
    return total


def derivative_record(data,E,R,clocks,slopes,record,M,F):
    role=record["representative"]
    rho,ups,aa,bb=(Dual(E,clocks[i],slopes[i]) for i in role)
    samples=[data["form"](DiagonalValue(Dual(E,E(i),E(0))),(aa,bb,ups),rho)[:2] for i in range(5)]
    require(all(isinstance(x,Dual) for row in samples for x in row),"dual polynomial result",role)
    left=[interpolate4(R,E,[samples[i][j].v for i in range(4)]) for j in (0,1)]
    dif=[interpolate4(R,E,[samples[i][j].d for i in range(4)]) for j in (0,1)]
    require(left==[M,F] and all(left[j](E(4))==samples[4][j].v and
                               dif[j](E(4))==samples[4][j].d for j in (0,1)),
            "jet interpolation fifth-value / exact zeroth certificate",role)
    A,B=syl_rows(M,F,E),syl_rows(dif[0],dif[1],E)
    derivative=E(0)
    for i in range(6):
        replace=A[:i]+[B[i]]+A[i+1:]
        derivative+=rank_det(replace,E)[1]
    simple=derivative!=E(0)
    require(not simple or record["rank"]==5,"simple resultant corank",role)
    lower=1 if simple else max(2,record["corank"])
    return {"representative":role,"length":record["length"],"corank":record["corank"],
            "M_parameter_jet":pad(dif[0],E,ABS_DEG,3),"F_parameter_jet":pad(dif[1],E,ABS_DEG,3),
            "padded_resultant_parameter_derivative":extensions_array(derivative,ABS_DEG),
            "simple":simple,"mu_lower":lower}


def mass_assignments(records):
    price=sum(x["length"]*x["mu_lower"] for x in records)
    require(price<=6,"first-jet order budget, retain diagnostics",price)
    found=[]
    def go(i,left,orders):
        if i==len(records):
            if not left:
                found.append(orders)
            return
        j=records[i]
        d=j["length"]
        # A nonzero first derivative fixes the order to one, not a lower bound.
        for extra in range(1 if j["simple"] else 1+left//d):
            go(i+1,left-d*extra,orders+[j["mu_lower"]+extra])
    go(0,6-price,[])
    require(found and all(sum(a*b["length"] for a,b in zip(s,records))==6 for s in found),
            "formal six-order assignments",price)
    return price,found


def run_jets(data,lines,manifest_sha,stdout_sha):
    E,R,t,labels=load_model(data,only(lines,"field "))
    require(only(lines,"retained support ")==carry(),"unchanged pair complement")
    cert=only(lines,"pair certification ")
    orbits=all_orbits()
    require(cert["coverage_sha256"]==hs(orbits) and cert["orbit_counts"]==
            [[i,ORBIT_COUNTS[i]] for i in sorted(ORBIT_COUNTS)]
            and cert["representatives"]==88 and cert["roles"]==420,"saved pair coverage")
    saved=[json.loads(s[14:]) for s in lines if s.startswith("pair survivor ")]
    require(hs(saved)==cert["survivor_records_sha256"],"exact saved pair list")
    lengths,price=check_cap(saved)
    require(lengths>=2 and lengths==cert["vanishing_individual_roles"] and price==cert["corank_cost"],
            "exact saved pair mass")
    lookup=dict(orbits)
    reps=[tuple(record["representative"]) for record in saved]
    require(reps==sorted(set(reps)) and all(rep in lookup for rep in reps),"saved representatives")
    nonfull=sum(x[2] for x in cert["rank_histogram"] if x[1]<6)
    require(nonfull==len(saved) and sum(x[2] for x in cert["rank_histogram"])==88,
            "saved rank histogram")
    J6,J7=R(data["j6"]),R(data["j7"])
    dx=(J7+J6*t).derivative()
    require(all(dx(w)!=E(0) for w in labels),"actual clock derivative denominator")
    slope=[-J6(w)/dx(w) for w in labels]
    require(all(dx(w)*slope[i]+J6(w)==E(0) and slope[i]**Q==slope[FROB[i]]
                for i,w in enumerate(labels)),"clock jets and Frobenius")
    report("clock slopes",[extensions_array(w,ABS_DEG) for w in slope])
    jets=[]
    for source,r in zip(saved,reps):
        rank,det,replayed,M,F=pair(data,E,R,labels,r,lookup[r])
        require(det==E(0) and rank==source["rank"] and replayed==source,"unchanged vanishing pair",r)
        v=derivative_record(data,E,R,labels,slope,source,M,F)
        report("pair jet",v)
        jets.append(v)
    price,opts=mass_assignments(jets)
    report("jet certification",{"pair_manifest_sha256":manifest_sha,"pair_stdout_sha256":stdout_sha,
                               "jet_records_sha256":hs(jets),"formal_lower_mass":price,
                               "mass_assignments":opts,"total_order":6,
                               "guard_zero_and_infinity_unchanged":True})
    report("retained support",carry())
    print("No fifth test, lift, valuation, or parameter exclusion evaluated.")


def main():
    args=argv[1:]
    if args==["pairs"]:
        run_pairs(checked_inputs())
    elif len(args)==3 and args[0]=="jets":
        lines=manifest_receipt(Path(__file__).resolve().parent,args[1],args[2])
        run_jets(checked_inputs(),lines,args[1],args[2])
    else:
        raise ValueError("choose pairs or jets with an independently approved pair receipt")


if __name__=="__main__":
    main()
