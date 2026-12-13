from hashlib import sha256
from json import loads
from pathlib import Path
from re import fullmatch
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit

SUP="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-homogeneous-support-p61"
JOINT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-joint-three-form-p61-selector"
CLEAN="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
THREE="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-3c01-projective-grade-seven-and-repeat-selector"
F_SRC="61a38b05b6c96f078ea3e7ff3ec2d5d8eed734d8e0fc07d8beb2d6c321321ad5"
J_SRC="812f868bde70feb5f18f4b16fce99194912777b0fa76ccdf358ac6fd0790d37e"
J_OBS="ad92b53e38b043985cacae632ba0498e485e30fdc770383353bab63d83e9447c"
L_OBS="59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d"
T_OBS="593b52e85d3a39c04d887b575dc07a55c8a765bef41039c17e2dc0f6142f8b62"

SPECS=(
 ("2601",1,"20","34"), ("3c01",1,"05","03"),
 ("16240a251b0f1a01",7,"1316271b242333","1b35250a32240e"),
 ("16060f301b323a0a2d3801",10,"171a0a1b04180e0b3125","2b0c112903202d08350a"),
 ("0e1f063b240c13053b10382233142c242101",17,"291b3c1d0e0c140f152c2b362b1927140a",
  "0e0c143c1f0b020b0219372e3b3a0f0c04"),
)


class Open(Exception):
    pass


def check(ok,why):
    if not ok:
        raise ValueError(why)


def need(ok,why):
    if not ok:
        raise Open(why)


def read(slug,file,digest):
    path=Path(__file__).resolve().parent.parent/slug/file
    with path.open("rb") as f:
        b=f.read(16385)
    check(len(b)<=16384 and sha256(b).hexdigest()==digest,"wrong immutable payload")
    return b.decode("utf-8")


def cut(text,a,b):
    check(text.count(a)==text.count(b)==1 and text.index(a)<text.index(b),
          "changed selector boundary")
    return text[text.index(a):text.index(b)]


def receipts():
    old=read(JOINT,"receipt.txt",J_OBS)
    rx=(r"factor ([0-9a-f]+) degree (\d+) multiplicity 1 affine-rank 1 detail "
        r"\[([0-9a-f]+):([0-9a-f]+)\]/- finite-gcd-degree 1 infinity 0 drops - OPEN")
    got=[]
    for row in old.splitlines():
        m=fullmatch(rx,row)
        if m:
            q,d,n,e=m.groups()
            got.append((q,int(d),n,e))
    check(tuple(got)==SPECS and sum(s[1]for s in got)==36,"wrong five named clean fields")
    clean=read(CLEAN,"receipt.txt",L_OBS)
    rows=[loads(a)for a in clean.splitlines()if a.startswith("{")]
    check(tuple((q["factor"],q["degree"])for q in rows)==tuple((f,d)for f,d,n,e in SPECS if f!="3c01")
          and all(q["d10"]!="-" and q["tenth-det"]!="-" for q in rows),
          "wrong authenticated lower units")
    three=read(THREE,"receipt.txt",T_OBS)
    check(three.splitlines()[0].startswith("3c01 raw lower wires {"),
          "wrong authenticated 3c01 lower read")


def one(spec,C,ops,program):
    factor,deg,num,den=spec
    fac=C(list(bytes.fromhex(factor)))
    check(fac.degree()==deg,"changed field degree")
    env,r=ops["field"](fac)
    exec(program,env)
    z=env["Z"]
    B,S,(d,E,delta,c),basics=env["frame"](r,True)
    need(all(x!=z for x in (d,E,delta,c,*basics)),"scaled cut or old coefficient pivot")
    need(B.degree()==2 and B[2]!=z and len(S)==2,"original scaled B10 leader or cut count")
    need(all(s.degree()>=0 and s.degree()<=5 for s in S),"original cut shapes")
    A0,A1=(env["pseudo"](s,B,5,2,180,180)[1]for s in S)
    as_field=lambda w:env["cc"](C(list(bytes.fromhex(w))))
    n,e=as_field(num),as_field(den)
    need(e!=z,"archived tenth denominator")
    check(B[2]*n*n+B[1]*n*e+B[0]*e*e==z,"archived tenth not on original scaled B10")
    check(all(s[0]*e+s[1]*n==z for s in (A0,A1))
          and (A0[1]!=z or A1[1]!=z),"incompatible earlier joint read")
    wire=ops["wire"]
    good=A0[1]!=z
    print(factor,"first",wire(A0[0]),wire(A0[1]),"second",wire(A1[0]),wire(A1[1]),
          "FIRST-CUT PAID" if good else "OPEN first reduced slope zero",flush=True)
    return deg if good else 0


def main():
    check(__debug__,"guard asserts must be enabled")
    setrlimit(RLIMIT_CPU,(4,5))
    setrlimit(RLIMIT_AS,(256<<20,256<<20))
    from flint import __version__, fmpz_mod_poly_ctx
    check(__version__=="0.9.0","pinned Python FLINT version")
    receipts()
    C=fmpz_mod_poly_ctx(61)
    src=read(JOINT,"replay.py",J_SRC)
    ops={"p":61,"C":C,"iv":lambda n:pow(n,-1,61),"__name__":"_fixed_fields"}
    exec(compile(cut(src,"\ndef field(q):\n","\ndef main():\n"),
                 "<pinned field helpers only>","exec"),ops)
    src=read(SUP,"replay.py",F_SRC)
    frame=cut(src,"class XPoly:\n","\ndef norm(b,s):\n")
    check("def frame(R, reciprocal):" in frame and "def main(" not in frame,
          "unintended frame import")
    prog=compile(frame,"<pinned cut coefficient frame only>","exec")
    paid=0
    for spec in SPECS:
        try:
            paid+=one(spec,C,ops,prog)
        except Open as err:
            print(spec[0],"OPEN",str(err),flush=True)
    print("original first slope paid/open of 36 geometric roots:",paid,36-paid,flush=True)


if __name__=="__main__":
    main()
