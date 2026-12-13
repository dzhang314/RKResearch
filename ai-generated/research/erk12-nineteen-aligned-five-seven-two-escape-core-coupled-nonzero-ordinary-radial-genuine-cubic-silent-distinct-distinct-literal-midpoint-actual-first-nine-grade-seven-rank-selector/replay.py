"""Exact held F61 first-nine rank gate at the literal midpoint, no twelfth."""
from hashlib import sha256
from json import dumps
from pathlib import Path
import os
import resource
import sys

PRIOR = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-nonzero-trace-joint-match-selector-typed-coefficients"
CODE_SHA = "bce7f368c2c8be2e9e8f12c30d786c2496d8db994a95fe6cbd9eb63c255be3bf"
OBS_SHA = "dedbb324c10e5a5836f007e53ef69845930faf3bd9bc0be098f3ee58bc963bc6"
SPECS = ((31,28,1), (57,20,1), (49,42,37,56,3,35,20,35,7,1), (11,6,55,0,15,38,53,13,25,1,54,37,31,54,40,53,3,25,44,37,48,51,31,1))


class Open(Exception):
    pass


def need(ok, reason):
    if not ok:
        raise Open(reason)


def take(path, want, cap):
    with path.open("rb") as stream:
        data = stream.read(cap+1)
    assert len(data) <= cap and sha256(data).hexdigest() == want
    return data.decode("utf-8")


def cut(src, a, b):
    assert src.count(a) == src.count(b) == 1 and src.index(a) < src.index(b)
    return src[src.index(a):src.index(b)]


def lower_chart(src):
    m = "\n def stage12(self,x11):\n"
    assert src.count(m) == 1
    part = src.split(m,1)[0]
    assert part.count("\n def phi(self,x):\n") == 1
    return part


def engine():
    p = Path(__file__).resolve().parent.parent / PRIOR / "replay.py"
    src = take(p,CODE_SHA,16384)
    receipt = take(p.with_name("receipt.txt"),OBS_SHA,8192)
    assert receipt.splitlines()[-3] == "fixed midpoint nonzero-trace old inverse locus tested/retained 36 0"
    line = "\ndef inverse(a,b):\n"
    assert src.count(line) == 1
    ns = {"__file__":str(p),"__name__":"_pinned_midpoint_rank_lower",
          "lower_chart":lower_chart}
    exec(compile(src.split(line,1)[0],"<pinned source authentication only>","exec"),ns)
    setup = cut(src,"\n    data=authenticate()\n","\n    kept=0\n")
    old = '    exec(compile(cp[0],"original lower Cramer Chart only","exec"),env)'
    assert setup.count(old) == 1
    setup = setup.replace(old,'    exec(compile(lower_chart(cp[0]),"only Chart through phi","exec"),env)')
    exec(compile("def fixed_setup():"+setup+"\n    return data,env,raw,E['coeff'],fac\n",
                 "<pinned four-field and literal provider setup>","exec"),ns)
    a = "\ndef field_check(data,env,raw,co,fc):\n"
    lower = cut(src,a,"\n    # Direct normalized trace, evaluated without choosing a clock.\n")
    assert lower.startswith(a)
    lower = ("\ndef lower_frame(data,env,raw,co,fc):\n"+lower[len(a):]
             +"\n    return A,K,t,xt,H,I,P,U,old,A.phi(x),Theta\n")
    exec(compile(lower,"<pinned midpoint old/lower input guards only>","exec"),ns)
    return ns


def row_gate(env, lower, field):
    A,K,t,Y,H,I,P,U,Pi,psi,Theta = lower
    one,zero = K.one,K.zero
    x,R = A.x,A.R
    pgcd,det,solve = (env[a] for a in ("pgcd","det","solve"))
    need(Pi == (x-one)*A.Q*A.T*(x-Y) and Pi.degree()==6 and Pi[6,]==one,
         "true monic six-singleton product")
    need(P.degree()==5 and P(one)==zero and P(2*one)==-K(4)/K(3)
         and H(one)==I(one) and I(one)!=zero, "actual filled/literal contacts")
    need(psi.degree()==7 and psi(zero)==zero and
         psi.diff(x)==x*(t*t)*A.d5(x*t) and Theta==(x-one/t)*psi,
         "true primitive and marker normalization")
    need(U.degree()==4 and U[4,]==one,"true monic lower receiver support")

    def divide(a,b,reason):
        q,r = divmod(a,b)
        need(not r and q*b == a,reason)
        return q

    def scalar(a):
        c = K.convert(a)
        high = [int(v)%61 for v in c.rep.to_list()]
        need(len(high) <= len(field)-1,"field coefficient width")
        back = zero
        for v in high:
            back = back*K.generator+K(v)
        need(back == c,"field coefficient multiply-back")
        return list(reversed(high)) if c != zero else []

    def wire(a):
        return [scalar(a.get((i,),zero)) for i in range(a.degree()+1)]

    xm1 = x-one
    L = divide(psi-P*(psi(2*one)/P(2*one)),x-2*one,"exact filled division")
    P1 = divide(P,xm1,"exact literal marker division")
    Kstar = divide(I*L-H*L(one),xm1,"exact literal contact division")
    smaller = divide(Pi,xm1,"exact literal singleton removal")
    need(smaller == A.Q*A.T*(x-Y) and smaller.degree()==5 and smaller[5,]==one,
         "true five-singleton monic quotient")
    cols = [H,H*x,H*x*x,I*P1,I*P1*x,Kstar]
    need(all(v.degree()<=7 for v in cols),"true column degree cap")
    remainders = [v%smaller for v in cols]
    rows = [[v.get((i,),zero) for v in remainders] for i in range(5)]
    payload = {"field":list(field),"Y":scalar(Y),"H":wire(H),"I":wire(I),
               "Pi":wire(Pi),"P":wire(P),"Psi":wire(psi),"Theta":wire(Theta),
               "U":wire(U)}
    for omit in (5,0,1,2,3,4):
        piv = [j for j in range(6) if j!=omit]
        square = [[row[j] for j in piv] for row in rows]
        minor = det(square,one)
        if minor == zero:
            continue
        v = solve(square,[-row[omit] for row in rows],one)
        need(v is not None,"normalized compressed kernel solve failed")
        u = list(v)
        u.insert(omit,one)
        assert len(u)==6 and all(sum((a*b for a,b in zip(row,u)),zero)==zero for row in rows)
        num = R.zero
        for pol,c in zip(cols,u):
            num += pol*c
        p0 = divide(num,smaller,"exact pure kernel quotient")
        need(p0.degree()<=2,"true degree-two ninth read")
        G = pgcd(U,p0)
        live, paid = R.one,U
        for _ in range(4):
            d = pgcd(paid,G)
            if d.degree()==0:
                break
            paid = divide(paid,d,"full primary-support deflation")
            live *= d
        assert paid*live==U and pgcd(paid,G).degree()==pgcd(paid,live).degree()==0
        assert not U%G and not p0%G
        payload.update(pivots=piv,minor=scalar(minor),p0=wire(p0),
                       full_gcd=wire(G),rank_paid_U=wire(paid),live_U=wire(live),
                       status="RANK-9-PAID" if live.degree()==0 else "OPEN live eleventh support")
        return payload
    payload.update(status="OPEN nonunit compressed rank",full_gcd=None,rank_paid_U=wire(R.one),
                   live_U=wire(U))
    return payload


def main():
    assert __debug__ and len(sys.argv)==1
    resource.setrlimit(resource.RLIMIT_CPU,(48,52))
    resource.setrlimit(resource.RLIMIT_AS,(1024*1024**2,1024*1024**2))
    ns = engine()
    initial = ns["fixed_setup"]()
    if initial is None:
        for cs in SPECS:
            print(dumps({"field":list(cs),"status":"OPEN literal old provider"},sort_keys=True))
        print("geometric old r roots fully paid/open",0,36)
        return
    data,env,raw,co,fac = initial
    assert tuple(tuple(f) for f in fac)==SPECS
    reports, paid = [],0
    for field in SPECS:
        try:
            payload = row_gate(env,ns["lower_frame"](data,env,raw,co,field),field)
        except (Open,ns["Open"]) as err:
            payload = {"field":list(field),"status":"OPEN "+str(err)}
        if payload["status"]=="RANK-9-PAID":
            paid += len(field)-1
        reports.append(payload)
    for item in reports:
        print(dumps(item,sort_keys=True,separators=(",",":")))
    print("geometric old r roots fully paid/open",paid,36-paid)
    print("No assertion on the true 11/12 repeat")


if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
