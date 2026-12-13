"""Held distinct-pair exterior determinant from the authenticated inert origin wires."""
from hashlib import sha256
from itertools import combinations
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys

P0 = 65537
PIN_SHA = "ce6e4d8f1b492a06a8f24147dbfc93187b8cb97e6813e82e717d3a4c99c4dcbf"
C_SHA = "5ea30265f2e072f2efa143b51cc6d05820ea8959dba45b07f5cecb32a6775554"
RANK_SHA = "f8ee81ddb3537beb6640c45764b380e20cc31e7fe8899704e7f07cd3b85af30a"
REPEAT_SHA = "60fd72409f188ea488c873507bf74085c9c69e4d074d9378adb418362179d0d4"
F4 = [9, -270, 3330, -13596, 17600]


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path, sha):
    with path.open("rb") as f:
        data = f.read(32769)
    need(len(data) <= 32768 and sha256(data).hexdigest() == sha,
         "immutable bounded source: " + path.name)
    return data


def inputs():
    here = Path(__file__).resolve().parent
    rows = [r.split("\t") for r in read(here/"PINNED.tsv",PIN_SHA).decode("utf-8").splitlines()]
    need(len(rows)==6 and len(set(map(tuple,rows)))==6, "six direct canonical pins")
    receipts = {}
    for h, s in rows:
        p = Path(s).parts
        need(len(p)==4 and p[:2]==("ai-generated","research")
             and all(x not in ("",".","..") for x in p),"fixed sibling source path")
        b = read(here.parent.joinpath(*p[2:]),h)
        if h in (C_SHA,RANK_SHA,REPEAT_SHA):
            receipts[h] = loads(b)
    c,q,r = (receipts[h] for h in (C_SHA,RANK_SHA,REPEAT_SHA))
    need((c["raw_degree"],c["remaining_radical_degree"])==(94,42)
         and (q["prime"],q["base_degree"],q["U_degree"],q["p_Psi_degree"])==(P0,38,4,2)
         and q["rank_sites"]=="physical 3..11" and any(q["determinant_ascending"])
         and q["status"]=="PAID actual first-nine grade-seven rank on the stated origin chart",
         "fixed origin scale and actual grade-seven rank receipt")
    need(r["rank_receipt_sha256"]==RANK_SHA
         and (r["prime"],r["base_degree"],r["U_degree"],r["p_Psi_degree"],r["R_degree"],
              r["F_repeat_degree"])==(P0,38,4,2,2,3)
         and r["status"]=="EMPTY true physical X11=X12 in stated degree38 origin chart"
         and any(r["determinant_ascending"]) and not r["distinct_test"]
         and not r["rank_recomputed"] and r["stage_rows_solved"]==0,
         "fixed original-repeat inert wires and no previous distinct test")
    live=sorted((v for v in c["factorization"] if v["paid_guard_factors"]==[]),
                key=lambda v:v["degree"])
    need([(v["degree"],v["multiplicity"]) for v in live]==[(4,1),(38,1)]
         and live[0]["factor_ascending"]==F4,"same archived primitive p38 factor")
    f=live[1]["factor_ascending"]
    need(type(f) is list and len(f)==39 and f[-1]>0 and f[-1]%P0
         and all(type(v) is int and v.bit_length()<=2048 for v in f),
         "bounded basis and unit integer p38 leader")
    seq=tuple(r[k] for k in ("U_wire","p_Psi_wire","R_inert_wire"))
    for a, n in zip(seq,(5,3,3)):
        need(type(a) is list and len(a)==n and bool(a[-1]),"literal nonzero leading wire and degree")
        for row in a:
            need(type(row) is list and len(row)<=38 and (not row or row[-1]!=0)
                 and all(type(z) is int and 0<=z<P0 for z in row),
                 "canonical ascending coefficient wire")
    return f,seq


class Ring:
    __slots__=("C","zero","one","f","products")

    def __init__(self, fl, coeff):
        self.C=fl.fmpz_mod_poly_ctx(P0)
        self.zero,self.one=self.C([]),self.C([1])
        self.f=self.C([x%P0 for x in coeff])*self.C([pow(coeff[-1]%P0,-1,P0)])
        need(self.f.degree()==38 and int(self.f[38])==1,"same monic residue basis")
        self.products=0

    def m(self,a,b):
        if not a or not b:
            return self.zero
        self.products+=1
        need(self.products<=512,"fixed exterior plus subset product cap")
        return (a*b)%self.f

    def wire(self,a):
        need(a.degree()<=37,"bounded power-basis remainder")
        return [int(x) for x in a.coeffs()]


def map6(K,U,p,R):
    m,z=K.m,K.zero
    a=m(R[1],p[0])-m(R[0],p[1])
    b=m(R[2],p[0])-m(R[0],p[2])
    c=m(R[2],p[1])-m(R[1],p[2])
    num={(0,1):a,(1,0):-a,(0,2):b,(2,0):-b,(1,2):c,(2,1):-c}
    for i in range(3):
        for j in range(3):
            need(m(p[i],R[j])-m(R[i],p[j])==num.get((i,j),z),
                 "literal (z-s) times divided difference, both orientations")

    u4=U[4]
    C=[[z for _ in range(4)] for _ in range(4)]
    for j in range(3):
        C[j+1][j]=u4
    for i in range(4):
        C[i][3]=-U[i]
    pairs=list(combinations(range(4),2))
    d0=m(m(u4,u4),a)
    d1=m(u4,b)
    out=[]
    for i,j in pairs:
        row=[]
        for k,l in pairs:
            plus=(C[i][k] if j==l else z)-(C[j][k] if i==l else z) \
                 +(C[j][l] if i==k else z)-(C[i][l] if j==k else z)
            wedge=m(C[i][k],C[j][l])-m(C[i][l],C[j][k])
            row.append((d0 if (i,j)==(k,l) else z)+m(d1,plus)+m(c,wedge))
        out.append(row)
    return out,(a,b,c)


def fixed_orientation():
    class Integers:
        zero=0

        @staticmethod
        def m(a,b):
            return a*b

    # U=2(X-1)^2(X-2)(X-4); distinct evaluation pair 1,2 despite its double root.
    U=(16,-44,42,-16,2)
    p=(1,1,1)
    R=(2,3,5)
    def at(a,x):
        return sum(v*x**i for i,v in enumerate(a))

    need(at(U,1)==at(U,2)==sum(i*v for i,v in enumerate(U))==0,
         "fixed nonseparable polynomial with two distinct evaluation roots")
    M,g=map6(Integers,U,p,R)
    ell=(1,3,7,2,6,4)  # determinants of the 2-column evaluations, lex order.
    raw=at(R,2)*at(p,1)-at(R,1)*at(p,2)
    need(g==(1,3,2) and raw==14 and raw==g[0]+3*g[1]+2*g[2],
         "independent fixed divided-difference sign")
    need(tuple(sum(ell[i]*M[i][j] for i in range(6)) for j in range(6))
         == tuple(56*v for v in ell),"independent exterior column-pair orientation")


def det6(K,rows):
    dp={0:K.one}
    seen=0
    for row in rows:
        nxt={}
        for mask,v in dp.items():
            for j,a in enumerate(row):
                if (mask>>j)&1 or not a or not v:
                    continue
                seen+=1
                y=K.m(v,a)
                if (mask>>(j+1)).bit_count()&1:
                    y=-y
                dst=mask|(1<<j)
                nxt[dst]=nxt.get(dst,K.zero)+y
        dp=nxt
    need(seen<=192,"one fixed 6-by-6 subset determinant")
    return dp.get(63,K.zero),seen


def timeout(_sig,_frame):
    raise TimeoutError("fixed distinct-pair residue witness cap")


def main():
    need(len(sys.argv)==1 and __debug__,"fixed distinct-only target")
    setrlimit(RLIMIT_CPU,(5,6))
    setrlimit(RLIMIT_AS,(192*2**20,192*2**20))
    signal(SIGALRM,timeout)
    alarm(9)
    f,seq=inputs()
    fixed_orientation()
    import flint as fl
    need(fl.__version__=="0.9.0","same original native interface")
    K=Ring(fl,f)
    U,p,R=([K.C(row) for row in a] for a in seq)
    rows,g=map6(K,U,p,R)
    d,ops=det6(K,rows)
    ans=dict(prime=P0,base_degree=38,exterior_dimension=6,
             source_repeat_receipt_sha256=REPEAT_SHA,divided_difference_ascending=[K.wire(a) for a in g],
             determinant_ascending=K.wire(d),
             status=("EMPTY true physical X11 != X12 in stated degree38 origin chart"
                     if d else "OPEN exact exterior determinant reduces to zero"),
             distinct_only=True,fixed_nonseparable_orientation_checked=True,
             companion_leader_inverted=False,discriminant_inverted=False,
             base_products=K.products,subset_products=ops,ancestor_sources_executed=0,
             receiver_roots_adjoined=0,stage_rows_solved=0)
    out=dumps(ans,sort_keys=True,separators=(",",":"))
    need(len(out.encode())+1<=8192,"one fixed bounded witness receipt")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
