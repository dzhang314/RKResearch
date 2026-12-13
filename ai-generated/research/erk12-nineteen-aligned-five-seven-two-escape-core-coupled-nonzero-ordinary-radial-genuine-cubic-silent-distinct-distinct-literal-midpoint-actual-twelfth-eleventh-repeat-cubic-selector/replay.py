"""Held literal-midpoint cubic repeat gate; consumes only archived rank wires."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
RANK = BASE + "literal-midpoint-actual-first-nine-grade-seven-rank-selector"
OPS = BASE + "nonzero-affine-literal-quartic-actual-first-nine-grade-seven-rank-selector"
RANK_SHA = "f4e93e3552179fbda74d4524aef0998e7b701334353dbc5db962eaf51e7576ad"
OPS_SHA = "204cdd70220ed52f54f65e5b7046da09ba7a056736f3f4762f5dffd325a3063e"
PREFIX_SHA = "4a3513e79df3eb53c59fd245dd8db16bd6cdda1f110d9fd050ef78ef5faa19f0"
SPECS = ((31,28,1), (57,20,1), (49,42,37,56,3,35,20,35,7,1),
         (11,6,55,0,15,38,53,13,25,1,54,37,31,54,40,53,3,25,44,37,48,51,31,1))


class Open(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Open(why)


def read(path, digest):
    with path.open("rb") as stream:
        data = stream.read(8193)
    if len(data) > 8192 or sha256(data).hexdigest() != digest:
        raise ValueError("wrong pinned source or observed receipt")
    return data


def helpers(src):
    mark = b"\ndef kernel(M,O):\n"
    if src.count(mark) != 1:
        raise ValueError("strict coefficient helper boundary")
    pre = src.split(mark,1)[0]
    if len(pre) != 3203 or sha256(pre).hexdigest() != PREFIX_SHA:
        raise ValueError("wrong coefficient prefix")
    env = {"__name__":"_pinned_coefficient_arithmetic"}
    exec(compile(pre,"<pinned scalar and polynomial operators>","exec"),env)
    return env


def two_rhs(m, rhs0, rhs1, O):
    n = 5
    z = [row+[u,v] for row,u,v in zip(m,rhs0,rhs1)]
    det = O.one
    for j in range(n):
        k = next((i for i in range(j,n) if z[i][j] != O.z),None)
        need(k is not None,"archived five-column pivot not a unit")
        if k != j:
            z[k],z[j] = z[j],z[k]
            det = O.neg(det)
        v = z[j][j]
        det = O.mul(det,v)
        iv = O.inv(v)
        z[j] = [O.mul(a,iv) for a in z[j]]
        for i in range(n):
            if i != j and z[i][j] != O.z:
                v = z[i][j]
                z[i] = [O.add(a,O.neg(O.mul(v,b))) for a,b in zip(z[i],z[j])]
    out = [[row[j] for row in z] for j in (n,n+1)]
    for col,rhs in zip(out,(rhs0,rhs1)):
        for row,y in zip(m,rhs):
            v = O.z
            for a,b in zip(row,col):
                v = O.add(v,O.mul(a,b))
            need(v == y,"fixed two-RHS multiply-back")
    return out[0],out[1],det


def case(env,data,f):
    O = env["extend"](f)
    B = env["B"]
    trim = env["trim"]
    deg = len(f)-1
    one,zero = O.one,O.z
    lift = lambda a: (a%61,) if a%61 else zero
    poly = lambda a: trim(a,zero)

    def scalar(a):
        need(type(a) is list and len(a)<=deg and (not a or a[-1]!=0)
             and all(type(v) is int and 0<=v<61 for v in a),"bad scalar wire")
        return tuple(a)

    def dec(a):
        need(type(a) is list and len(a)<=10,"bad polynomial wire")
        cs = tuple(map(scalar,a))
        need(cs==poly(cs),"noncanonical polynomial wire")
        return cs

    def enc(g):
        return [list(c) for c in g]

    def cut(a,b,label):
        need(b and b[-1]==one,"expected exact monic division")
        q,r = O.div(a,b)
        need(not r and O.times(q,b)==a,label)
        return q

    H,I,P,Pi,psi,Theta,U = (dec(data[k]) for k in ("H","I","P","Pi","Psi","Theta","U"))
    Y = scalar(data["Y"])
    need(data["status"]=="RANK-9-PAID" and data["full_gcd"]==[[1]]
         and data["live_U"]==[[1]] and dec(data["rank_paid_U"])==U,
         "original first-nine rank not fully paid")
    need([len(H),len(I),len(P),len(Pi),len(psi),len(Theta),len(U)]==[6,3,6,7,8,9,5]
         and U[-1]==Pi[-1]==one,"original common-scale wire degrees and monicity")
    need(O.value(Pi,Y)==zero and O.value(H,one)==O.value(I,one)!=zero,
         "literal and tenth contact wire check")
    m1 = (lift(-1),one)
    m2 = (lift(-2),one)
    Pi1 = cut(Pi,m1,"literal old factor")
    P1 = cut(P,m1,"literal marker factor")
    p2 = O.value(P,lift(2))
    need(P[0]==lift(4*B.inv(3)) and P[-1]==lift(-11*B.inv(2))
         and p2==lift(-4*B.inv(3)) and p2!=zero,"fixed marker units")
    ds = (-1,20,-120,300,-330,132)
    t = B.inv(2)
    need(P==poly(lift(-4*B.inv(3)*a*pow(t,j,61)) for j,a in enumerate(ds))
         and psi==(zero,zero)+tuple(lift(a*pow(t,j+2,61)*B.inv(j+2)) for j,a in enumerate(ds))
         and Theta==O.times(m2,psi),"literal primitive coefficients and scale")
    ip2 = O.inv(p2)

    def filled(q):
        return cut(O.sub(q,O.scale(P,O.mul(O.value(q,lift(2)),ip2))),m2,
                   "exact filled output factor")

    b = O.neg(one)
    bb = O.scale(O.times(m2,H),b)
    r1 = poly((O.mul(O.at(bb,0),O.inv(P[0])),O.mul(O.at(bb,6),O.inv(P[-1]))))
    w = O.sub(bb,O.times(P,r1))
    need(len(w)<=6 and O.at(w,0)==zero,"original scalar input degree or constant")
    S = poly((zero,)+tuple(O.mul(a,lift(B.inv(j+1))) for j,a in enumerate(w)))
    need(O.at(S,0)==zero and poly(O.mul(S[j],lift(j)) for j in range(1,len(S)))==w,
         "original zero-constant scalar primitive")
    L,E = filled(psi),filled(S)
    L1,E1 = O.value(L,one),O.value(E,one)
    KL = cut(O.sub(O.times(I,L),O.scale(H,L1)),m1,"exact literal pure RHS")
    KE = cut(O.sub(O.times(I,E),O.scale(H,E1)),m1,"exact literal particular RHS")
    J = O.times(I,P1)
    cols = [H,(zero,)+H,(zero,zero)+H,J,(zero,)+J,KL]
    need(len(Pi1)==6 and all(len(v)<=8 for v in cols) and len(KE)<=7,
         "true five-row compression")
    cols0 = [O.rem(v,Pi1) for v in cols]
    piv = data["pivots"]
    need(type(piv) is list and len(piv)==5 and sorted(set(piv))==piv
         and all(type(j) is int and 0<=j<6 for j in piv),"archived pivot shape")
    omit = next(j for j in range(6) if j not in piv)
    remE = O.rem(KE,Pi1)
    M = [[O.at(cols0[j],i) for j in piv] for i in range(5)]
    u,v,det = two_rhs(M,[O.neg(O.at(cols0[omit],i)) for i in range(5)],
                     [O.neg(O.at(remE,i)) for i in range(5)],O)
    need(det!=zero and det==scalar(data["minor"]),"archived actual unit minor")
    u.insert(omit,one)
    v.insert(omit,zero)

    def model(coeff,offset,offset1,comp):
        d,b1,c = poly(coeff[:3]),poly(coeff[3:5]),coeff[5]
        C = O.sub(O.times(m1,d),poly((O.add(offset1,O.mul(c,L1)),)))
        K = O.plus(offset,O.plus(O.times(P,b1),O.scale(L,c)))
        num = O.plus(O.times(H,C),O.times(I,K))
        ck = comp
        for a,h in zip(coeff,cols):
            ck = O.plus(ck,O.scale(h,a))
        need(len(C)<=4 and len(K)<=7 and O.times(m1,ck)==num,
             "exact literal-coordinate multiply-back")
        return C,K,cut(num,Pi,"exact six-singleton output division")

    C0,K0,p0 = model(u,(),zero,())
    C3,K,R = model(v,E,E1,KE)
    need(len(p0)<=3 and len(R)<=3 and p0==dec(data["p0"]) and O.gcd(U,p0)==(one,),
         "true quadratic degree and archived ninth kernel")
    F3 = cut(O.sub(O.times(C3,K0),O.times(C0,K)),Pi,"exact cubic old-factor division")
    need(len(F3)<=4 and O.times(I,F3)==O.sub(O.times(C3,p0),O.times(C0,R)),
         "cubic degree and exact upper-slope numerator")
    G = O.gcd(U,F3)
    need(G and G[-1]==one and not O.rem(U,G) and not O.rem(F3,G),"full common gcd")
    live, paid = (one,),U
    for _ in range(4):
        d = O.gcd(paid,G)
        if d == (one,):
            break
        paid = cut(paid,d,"exact primary-support split")
        live = O.times(live,d)
    need(O.times(live,paid)==U and O.gcd(paid,G)==(one,),
         "full live support with multiplicities")
    return {"field":list(f),"omitted":omit,"F3":enc(F3),"degree":len(F3)-1,
            "full_gcd":enc(G),"live_U":enc(live),"excluded_U":enc(paid),
            "status":"EMPTY true X12=X11" if G==(one,) else "OPEN true X12=X11"}


def main():
    if len(sys.argv)!=1 or not __debug__:
        raise ValueError("fixed inputs only; no disabled checks")
    setrlimit(RLIMIT_CPU,(6,7))
    setrlimit(RLIMIT_AS,(128*2**20,128*2**20))
    root = Path(__file__).resolve().parent.parent
    lines = read(root/RANK/"receipt.txt",RANK_SHA).decode("utf-8").splitlines()
    if len(lines)!=6 or lines[4:]!=["geometric old r roots fully paid/open 36 0",
                                   "No assertion on the true 11/12 repeat"]:
        raise ValueError("wrong rank receipt scope")
    rows = list(map(loads,lines[:4]))
    if [tuple(d["field"]) for d in rows]!=list(SPECS):
        raise ValueError("wrong exact four residue fields")
    env = helpers(read(root/OPS/"replay.py",OPS_SHA))
    done = 0
    for data,f in zip(rows,SPECS):
        try:
            answer = case(env,data,f)
        except Open as err:
            answer = {"field":list(f),"status":"OPEN guard","reason":str(err)}
        if answer["status"]=="EMPTY true X12=X11":
            done += len(f)-1
        print(dumps(answer,sort_keys=True,separators=(",",":")),flush=True)
    print("geometric old r roots repeat-excluded/open",done,36-done,flush=True)
    print("True X12=X11 only; no assertion about distinct clocks or a trace fork",flush=True)


if __name__=="__main__":
    main()
