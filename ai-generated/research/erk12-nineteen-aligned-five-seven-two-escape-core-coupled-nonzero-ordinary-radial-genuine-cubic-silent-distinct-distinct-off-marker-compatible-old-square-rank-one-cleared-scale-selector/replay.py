"""Held exact Sylvester projection for the off-marker old rank-one branch."""
from ast import literal_eval
from fractions import Fraction
from hashlib import sha256
from json import dumps
from math import factorial, gcd, lcm
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
MID = BASE + "literal-midpoint-pre-f-compatible-old-square-exact-q-gcd-selector"
MID_SHA = "65ea1385e5c30e5817045637b500e812c3047164cbca67a721282664742f3185"
F_CAP, G_CAP = (14, 5), (18, 6)
T_CAP = G_CAP[1]*F_CAP[0] + F_CAP[1]*G_CAP[0]
R_SIZE = F_CAP[1] + G_CAP[1]
PIVOT_BITS, VALUE_BITS, OUTPUT_CAP = 512, 8192, 1024*1024


def need(ok, why):
    if not ok:
        raise ValueError(why)


def midpoint():
    p = Path(__file__).resolve().parent.parent / MID / "receipt.txt"
    with p.open("rb") as f:
        data = f.read(4097)
    need(len(data)<=4096 and sha256(data).hexdigest()==MID_SHA,
         "wrong pinned exact midpoint witness")
    rows = data.decode("utf-8").splitlines()
    need(len(rows)==5 and rows[2].endswith("raw gcd primitive [1]")
         and rows[4]=="EMPTY compatible old-square rank loss on the actual midpoint ingress",
         "wrong midpoint witness scope")
    ans = []
    for row,label,degree in zip(rows,"FG",(5,7)):
        prefix = label+" primitive ascending "
        need(row.startswith(prefix) and row.endswith(" degree "+str(degree)),
             "wrong midpoint coefficient record")
        a = literal_eval(row[len(prefix):].split(" degree ",1)[0])
        need(type(a) is list and len(a)==degree+1 and all(type(x) is int for x in a),
             "wrong midpoint exact coefficients")
        ans.append(a)
    return ans


def poly_terms(P):
    return {(int(i),int(j)):Fraction(int(a.numerator),int(a.denominator))
            for (i,j),a in P.to_dict().items()}


def at_t(P,t,degree):
    a = [Fraction(0)]*(degree+1)
    for (i,j),c in poly_terms(P).items():
        need(j<=degree,"comparison degree")
        a[j] += c*t**i
    return a


def at_r(P,r,degree):
    a = [Fraction(0)]*(degree+1)
    for (i,j),c in poly_terms(P).items():
        need(i<=degree,"comparison degree")
        a[i] += c*r**j
    return a


def primitive_rows(P,cap):
    d = poly_terms(P)
    bt = (max(i for i,j in d),max(j for i,j in d))
    need(bt[0]<=cap[0] and bt[1]<=cap[1],"polynomial bidegree cap")
    a = lcm(*(c.denominator for c in d.values()))
    ints = {(i,j):int(c*a) for (i,j),c in d.items()}
    need(all(d[k]*a==v for k,v in ints.items()),"exact coefficient clearing")
    g = gcd(*ints.values())
    need(g>0,"nonzero primitive content")
    rows = [[0]*(cap[0]+1) for j in range(cap[1]+1)]
    for (i,j),c in ints.items():
        rows[j][i] = c//g
        need(rows[j][i]*g==c and rows[j][i].bit_length()<=256,
             "primitive coefficient bound or multiply-back")
    return bt, rows


def build(fl, witness):
    ring = fl.fmpq_mpoly_ctx.get(("t","r"),"lex")
    t,r = ring.gens()
    half,quarter = fl.fmpq(1,2),fl.fmpq(1,4)

    def d5(x):
        return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

    A,B = d5(2*t),d5(t)
    q = 528*t**4-528*t**3+180*t*t-24*t+1  # Q_t, not Q(2).
    ll = 1584*t**4-1320*t**3+360*t*t-36*t+1
    cc = 88*t**3-66*t*t+15*t-1
    b1 = 3-40*t
    b2 = -2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
    b3 = -528*t**5
    kt = (11*A+4*b3-16*B)*quarter
    w = 2+2*b1+4*b2+8*b3
    need(w==-80*t*q and ll-q==12*t*cc,"literal harmonic and secant scale")
    need(b1+2-2*w-4*kt==480*t*t*cc and b2+2*b3-half+w+2*kt==-20*t*ll,
         "exact affine numerator coefficients")

    z = 2-r
    fr = r*r*z
    h = 2+b1*r+(b2+2*b3)*r*r
    jh,qh = -2*r*z,w*r*r
    gh = h+qh-jh*quarter
    M = qh+2*gh
    Z0 = 2*qh+(5*h-jh)*half
    n0 = ll*z-2*q
    P1 = -40*n0
    p = t*P1                         # wN, with no inversion of t or Q_t.
    C = 2*n0
    Znum = (q*gh-z*n0*half)*half       # Q_t·hζ.
    wZ = (w*gh-z*p)*half
    need(2*q*p==w*n0 and q*wZ==w*Znum,"exact compensated common scale")
    need(-2*w*r*r*Znum==4*z*q*(kt*fr-h)-q*gh*(w*r*r-2*z*z),
         "original cleared zeta equation")
    D = 2*q*(2*h-gh)+z*n0-q*(3*A+4*b3)*fr
    need(D==4*q*h-4*Znum-q*(3*A+4*b3)*fr,"exact old product coefficient")
    A0 = M*(2*z+w*r)-4*r*(wZ-w*Z0)
    F = r*C*A0-8*M*D
    Bc = 2*D-r*C*(w*r+z*half)
    KC = 2*M*gh+r*p*(M+4*Z0)
    WW = w*h-wZ
    V1 = -80*q*(3*qh-2*h)-2*z*P1
    tail = C*WW+2*w*D
    G7 = Bc*KC+2*r**3*p*tail
    G = 2*Bc*P1*(M+4*Z0)-r*C*gh*V1+4*r*r*P1*tail
    need(t*r*G==2*G7+gh*F,"exact tr cancellation and old compatibility sign")
    need(at_r(F,0,14)==at_r(-128*ll,0,14)
         and at_r(G7,0,19)==at_r(128*ll,0,19)
         and at_r(F,2,14)==at_r(-64*q*w*w,2,14),
         "formal boundary multiply-backs")
    fm,gm = witness
    need(at_t(F,Fraction(1,2),5)==[-4*a for a in fm]
         and at_t(G7,Fraction(1,2),7)==gm
         and at_t(G,Fraction(1,2),6)[6]!=0,
         "literal midpoint exact coefficient and full-degree comparison")
    return primitive_rows(F,F_CAP),primitive_rows(G,G_CAP)


def horner(a,t):
    v = 0
    for z in reversed(a):
        v = v*t+z
    return v


def sylvester_at(fl, F, G, t):
    a = [horner(row,t) for row in reversed(F)]
    b = [horner(row,t) for row in reversed(G)]
    need(len(a)==F_CAP[1]+1 and len(b)==G_CAP[1]+1
         and all(v.bit_length()<=PIVOT_BITS for v in a+b),
         "padded rows and integer entry cap")
    m,n = F_CAP[1],G_CAP[1]
    rows = [[0]*i+a+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+b+[0]*(m-1-i) for i in range(m)]
    need(len(rows)==R_SIZE and all(len(row)==R_SIZE for row in rows),
         "fixed padded Sylvester dimensions")
    val = int(fl.fmpz_mat(rows).det())
    need(val.bit_length()<=VALUE_BITS,"integer determinant bit cap")
    return val


def interpolate(fl, F, G):
    nodes = range(-87,88)
    need(len(nodes)==T_CAP+1 and R_SIZE==11,"fixed interpolation budget")
    values = [sylvester_at(fl,F,G,x) for x in nodes]
    diff = values[:]
    C = fl.fmpz_poly
    common = factorial(T_CAP)
    den = 1
    falling = C([1])
    num = C([0])
    for j,x in enumerate(nodes):
        num += falling*(diff[0]*(common//den))
        falling *= C([-x,1])
        den *= j+1
        diff = [b-a for a,b in zip(diff,diff[1:])]
    raw = [int(x) for x in num.coeffs()]
    need(all(x%common==0 for x in raw),"exact integer interpolation division")
    raw = [x//common for x in raw]
    need(raw and raw[-1] and len(raw)<=T_CAP+1
         and all(x.bit_length()<=VALUE_BITS for x in raw),
         "nonzero resultant and exact degree/size cap")
    need(all(horner(raw,t)==v for t,v in zip(nodes,values)),
         "every exact interpolation multiply-back")
    need(horner(raw,88)==sylvester_at(fl,F,G,88),"fixed exact holdout")
    return raw


def primitive(a):
    g = gcd(*a)
    need(g>0 and a[-1]!=0,"nonzero integer polynomial")
    if a[-1]<0:
        g = -g
    b = [x//g for x in a]
    need([g*x for x in b]==a,"primitive resultant multiply-back")
    return b,g


def classify(fl, raw, F, G):
    C,Q = fl.fmpz_poly,fl.fmpq_poly
    result,scalar = primitive(raw)
    content,factors = C(result).factor()
    t = Q([0,1])

    def d5(x):
        return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

    guards = (("t",t),("A=D5(2t)",d5(2*t)),
              ("Q_t",528*t**4-528*t**3+180*t*t-24*t+1),("D5(t)",d5(t)))
    back = C([int(content)])
    seen = set()
    out = []
    for f,m in sorted(factors,key=lambda row:(row[0].degree(),tuple(map(int,row[0].coeffs())))):
        p = list(map(int,f.coeffs()))
        d,e = f.degree(),int(m)
        need(len(p)==d+1 and d>=1 and e>=1 and all(v.bit_length()<=VALUE_BITS for v in p)
             and tuple(p) not in seen,"bounded distinct factor records")
        seen.add(tuple(p))
        back *= f**e
        mod = Q(p)

        def remainder(a):
            k,b = divmod(a,mod)
            need(k*mod+b==a and b.degree()<mod.degree(),"exact field-base remainder")
            return b

        removed = [label for label,a in guards if not remainder(a)]
        rec = {"factor":p,"exponent":e,"degree":d,"exact_t_guards":removed}
        if removed:
            rec["status"] = "OUTSIDE paid t guards"
        else:
            rec["status"] = "OPEN necessary scale"
            rec["specialized_r_degrees"] = [
                max((i for i,a in enumerate(L) if remainder(Q(a))),default=-1) for L in (F,G)
            ]
        out.append(rec)
    need(back==C(result) and sum(o["degree"]*o["exponent"] for o in out)==len(raw)-1,
         "full exact factorization multiply-back")
    return result,scalar,out


def main():
    need(len(sys.argv)==1 and __debug__,"immutable inputs and active checks only")
    setrlimit(RLIMIT_CPU,(35,40))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    import flint as fl
    need(fl.__version__=="0.9.0","pinned exact arithmetic interface")
    (fbd,F),(gbd,G) = build(fl,midpoint())
    raw = interpolate(fl,F,G)
    result,scalar,records = classify(fl,raw,F,G)
    live = [x for x in records if not x["exact_t_guards"]]
    head = {"F5_bidegree":fbd,"G6_bidegree":gbd,
            "fixed_integer_determinants":T_CAP+2,"exact_padded_shape":[5,6],
            "resultant_t_degree":len(raw)-1,"primitive_content_bit_length":scalar.bit_length(),
            "primitive_resultant_sha256":sha256(dumps(result,separators=(",",":")).encode()).hexdigest()}
    tail = {"live_factor_count":len(live),"live_scale_degree_radical":sum(x["degree"] for x in live),
            "live_scale_degree_with_multiplicity":sum(x["degree"]*x["exponent"] for x in live),
            "status":"OPEN necessary exact scale support" if live else "EMPTY on paid original chart"}
    output = "\n".join(dumps(x,sort_keys=True,separators=(",",":")) for x in [head,*records,tail])
    need(len(output.encode())+1<=OUTPUT_CAP,"one fixed bounded receipt")
    print(output,flush=True)


if __name__=="__main__":
    main()
