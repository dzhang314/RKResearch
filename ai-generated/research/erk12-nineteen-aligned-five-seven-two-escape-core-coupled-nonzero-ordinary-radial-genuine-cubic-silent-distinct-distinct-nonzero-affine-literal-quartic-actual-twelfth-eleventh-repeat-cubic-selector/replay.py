from ast import literal_eval
from hashlib import sha256
from json import loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit

RANK = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-actual-first-nine-grade-seven-rank-selector"
CLEAN = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
R_SHA = "69d50f5f3d4fbeb621ccae38d30dd57b03a77f0ed7a3478908abd54c5fd4636f"
C_SHA = "59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d"
SRC_SHA = "204cdd70220ed52f54f65e5b7046da09ba7a056736f3f4762f5dffd325a3063e"


def want(ok,msg):
    if not ok:
        raise ValueError(msg)


def get(path,digest):
    with path.open("rb") as f:
        b=f.read(16*1024+1)
    want(len(b)<=16*1024 and sha256(b).hexdigest()==digest,"wrong pinned payload")
    return b


def helpers(src):
    splitter=b"\ndef kernel(M,O):\n"
    want(src.count(splitter)==1,"changed helper boundary")
    env={"__name__":"_coefficient_helpers"}
    exec(compile(src.split(splitter,1)[0],"<authenticated rank helpers>","exec"),env)
    return env


def picked(line,wire):
    a=wire+" pivots [0, 1, 2, 3, 4, 5] minor "
    b=" gcd ['01'] RANK-9-PAID"
    want(line.startswith(a) and line.endswith(b),"unpaid rank receipt")
    minor,p0=line[len(a):-len(b)].split(" p0 ")
    p0=literal_eval(p0)
    want(type(p0) is list and len(p0)==3 and all(type(k) is str for k in p0),
         "unexpected rank kernel wires")
    return minor,p0


def solve2(mat,rr,ff,O):
    Z=[r+[rr[j],ff[j]] for j,r in enumerate(mat)]
    det=O.one
    for j in range(6):
        k=next((i for i in range(j,6) if Z[i][j]!=O.z),None)
        want(k is not None,"paid minor failed")
        if k!=j:
            Z[k],Z[j]=Z[j],Z[k]
            det=O.neg(det)
        v=Z[j][j]
        det=O.mul(det,v)
        iv=O.inv(v)
        Z[j]=[O.mul(z,iv) for z in Z[j]]
        for i in range(6):
            if i!=j and Z[i][j]!=O.z:
                d=Z[i][j]
                Z[i]=[O.add(a,O.neg(O.mul(d,b))) for a,b in zip(Z[i],Z[j])]
    a=[r[6]for r in Z]
    b=[r[7]for r in Z]
    for i,row in enumerate(mat):
        for col,rhs in ((a,rr),(b,ff)):
            val=O.z
            for u,v in zip(row,col):
                val=O.add(val,O.mul(u,v))
            want(val==rhs[i],"two RHS multiply-back")
    return a,b,det


def case(env,data,wire,deg,read):
    ground=env["ground_digits"]
    f=ground(wire)
    want(len(f)==deg+1 and data["degree"]==deg,"field degree")
    O=env["extend"](f)
    B=env["B"]
    trim=env["trim"]
    out=lambda a: bytes(a).hex() if a else "-"
    pol=lambda a: trim(a,O.z)

    def dec(a):
        def unpack(s):
            if s=="-":
                return O.z
            b=ground(s)
            want(b and b[-1] and len(b)<len(f),"coefficient wire")
            return b
        return pol(map(unpack,a))

    minor,oldp0=read
    H,I,U,Pi,Theta=[dec(data[k])for k in ("H","I","U","old","Theta")]
    want([len(H),len(I),len(U),len(Pi),len(Theta)]==[6,3,5,7,9]
         and U[-1]==Pi[-1]==O.one,"paid coefficient shapes")
    lift=lambda a: (a%61,) if a%61 else O.z
    fixed=(-1,20,-120,300,-330,132)
    P=tuple(lift(-4*a*pow(7,j,61)*B.inv(3*42%61))for j,a in enumerate(fixed))
    Spsi=(O.z,O.z)+tuple(lift(a*pow(7,j+2,61)*B.inv(j+2))for j,a in enumerate(fixed))
    X=(O.z,O.one)
    X2=(lift(-2),O.one)
    want(Theta==O.times(Spsi,(lift(-B.inv(7)),O.one)),"exact Theta transport")
    p2=O.value(P,lift(2))
    want(p2==lift(-4*B.inv(3)) and P[0]!=O.z and P[-1]!=O.z,"fixed marker units")

    def cut(a,b,label):
        u,v=O.div(a,b)
        want(not v and O.times(u,b)==a,label)
        return u

    def filled(q):
        return cut(O.sub(q,O.scale(P,O.mul(O.value(q,lift(2)),O.inv(p2)))),
                   X2,"exact filled factor")

    bb=O.scale(O.times(X2,H),lift(-1))
    r1=(O.mul(bb[0],O.inv(P[0])),O.mul(O.at(bb,6),O.inv(P[-1])))
    w=O.sub(bb,O.times(P,r1))
    want(len(w)<=6 and O.at(w,0)==O.z,"original scalar input cap")
    S=(O.z,)+tuple(O.mul(a,lift(B.inv(j+1)))for j,a in enumerate(w)) if w else ()
    deriv=pol(O.mul(S[j],lift(j))for j in range(1,len(S)))
    want(deriv==w and O.at(S,0)==O.z,"original scalar primitive")
    L,E=filled(Spsi),filled(S)
    want(len(L)<=7 and len(E)<=6,"true compressed bounds")
    IP=O.times(I,P)
    cols=[(O.z,)*j+H for j in range(4)]+[IP,O.times(X,IP)]
    C=[O.rem(p,Pi)for p in cols]
    M=[[O.at(p,j)for p in C]for j in range(6)]
    def rhs(a):
        r=O.rem(O.times(I,a),Pi)
        return [O.neg(O.at(r,j))for j in range(6)]
    a,b,det=solve2(M,rhs(L),rhs(E),O)
    want(out(det)==minor,"changed paid minor")
    C0,C3=pol(a[:4]),pol(b[:4])
    K0=O.plus(O.times(P,pol(a[4:])),L)
    K=O.plus(O.times(P,pol(b[4:])),E)
    kernel=cut(O.plus(O.times(H,C0),O.times(I,K0)),Pi,"true p0 cut")
    want(kernel==dec(oldp0) and len(kernel)<=3,"changed paid p0 direction")
    R=cut(O.plus(O.times(H,C3),O.times(I,K)),Pi,"particular output cut")
    want(len(R)<=3,"particular quotient degree")
    A=O.sub(O.times(C3,kernel),O.times(R,C0))
    G=cut(A,I,"exact I deflation of the Schur numerator")
    want(len(G)<=4 and O.times(Pi,G)==O.sub(O.times(C3,K0),O.times(C0,K)),
         "true cubic cap and independent multiply-back")
    common=O.gcd(U,G)
    empty=len(common)==1
    print(wire,"cubic",list(map(out,G)),"degree",len(G)-1,"gcd",list(map(out,common)),
          "EMPTY true X12=X11" if empty else "OPEN true X12=X11",flush=True)
    return deg if empty else 0


def main():
    setrlimit(RLIMIT_CPU,(3,4))
    setrlimit(RLIMIT_AS,(128*2**20,128*2**20))
    base=Path(__file__).resolve().parent.parent
    rank=get(base/RANK/"receipt.txt",R_SHA).decode("utf-8").splitlines()
    clean=get(base/CLEAN/"receipt.txt",C_SHA).decode("utf-8").splitlines()
    env=helpers(get(base/RANK/"replay.py",SRC_SHA))
    fixed=(("2601",1),("16240a251b0f1a01",7),("16060f301b323a0a2d3801",10),
           ("0e1f063b240c13053b10382233142c242101",17))
    rec=[loads(s)for s in clean if s.startswith("{")]
    want([(s["factor"],s["degree"])for s in rec]==list(fixed),"unexpected lower wires")
    want(len(rank)==6 and rank[4]=="geometric roots rank-nine paid/open on four fields: 35 0"
         and rank[5]=="3c01 OPEN: authenticated raw coefficient wires not archived; no replay",
         "unexpected paid-rank coverage")
    paid=sum(case(env,s,f,d,picked(r,f))for s,(f,d),r in zip(rec,fixed,rank[:4]))
    print("geometric scales true X12=X11 excluded/open on paid four fields:",paid,35-paid,flush=True)
    print("3c01 untouched; no assertion about distinct or outside-ingress clocks",flush=True)


if __name__=="__main__":
    main()
