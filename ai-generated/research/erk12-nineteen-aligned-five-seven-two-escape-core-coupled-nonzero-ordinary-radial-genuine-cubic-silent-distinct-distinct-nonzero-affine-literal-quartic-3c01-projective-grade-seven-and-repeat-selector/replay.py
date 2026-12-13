from hashlib import sha256
from json import dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from textwrap import dedent, indent

PROJ="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-3c01-projective-joint-match-p61-selector"
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
LOWER="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
JOINT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-joint-three-form-p61-selector"
RANK="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-actual-first-nine-grade-seven-rank-selector"
REPEAT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-actual-twelfth-eleventh-repeat-cubic-selector"
PSHA="9ece9f29fd73ed5891c052411b65ea316898a4af377398b3e5a9596f332c1343"
PREC="bc108020f1553378dcf49d7737860c9c06640bbd78e26b7a155140e82ff0e96d"
CSHA="6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791"
LSHA="509bb5d332b5b31f2df3bc267868e318e499c4a9512f56eb94b1dcfac8d65a04"
JREC="ad92b53e38b043985cacae632ba0498e485e30fdc770383353bab63d83e9447c"
LREC="59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d"
RSHA="204cdd70220ed52f54f65e5b7046da09ba7a056736f3f4762f5dffd325a3063e"
SSHA="ba9cdb7cf80acc35309fb1373ab2da58729a47c47089fd3236a4120270c83ecc"


class Open(Exception):
    pass


def need(ok,reason):
    if not ok:
        raise Open(reason)


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def read(slug,name,digest):
    p=Path(__file__).resolve().parent.parent/slug/name
    with p.open("rb") as f:
        b=f.read(32769)
    check(len(b)<=32768 and sha256(b).hexdigest()==digest,"wrong pinned payload")
    return b.decode("utf-8")


def slice1(s,a,b):
    check(s.count(a)==s.count(b)==1 and s.index(a)<s.index(b),"changed slice")
    return s[s.index(a):s.index(b)]


def cut_stage12(src):
    m="\n def stage12(self,x11):\n"
    check(src.count(m)==1,"original Chart end of lower prefix")
    pref=src.split(m,1)[0]
    check(pref.count("\n def phi(self,x):\n")==1,"original pure primitive missing")
    return pref


def lower():
    prior=read(PROJ,"replay.py",PSHA)
    obs=read(PROJ,"receipt.txt",PREC)
    check(obs.splitlines()[0]=="3c01 raw reduced degree 3 chosen lambda 0 transformed monic degree 4",
          "wrong previously observed raw shape")
    inp=slice1(prior,'\n    j=read(JOINT,"receipt.txt",JREC)\n','\n    s=read(MID,"replay.py",MSHA)\n')
    a="s.split(cut,1)[0].replace(orig,repl)"
    check(inp.count(a)==1,"original Chart splice site")
    inp=inp.replace(a,"cut_stage12(s.split(cut,1)[0]).replace(orig,repl)")
    ns={k:globals()[k] for k in
        ("read","JOINT","JREC","LOWER","LREC","CHART","CSHA","cut_stage12")}
    exec(compile("def lower_inputs():"+inp+"\n    return env\n",
                 "<pinned raw-lower input cut>","exec"),ns)
    E=ns["lower_inputs"]()

    # Only the previous exact coefficient/source comparison, no reverse trace code.
    clean=read(LOWER,"replay.py",LSHA)
    h=slice1(clean,"\n    # Independent literal secant/head read,","\n    need(H(one)==I(one)")
    F={"need":need}
    exec(compile("def pay_head(A,K,t,r,Y,gcd):\n    x,R=A.x,A.R\n    one,zero=K.one,K.zero"+h+"\n",
                 "<pinned original head comparison>","exec"),F)

    setup=slice1(prior,'\n    q=E["Poly"].from_dict(', '\n    try:\n        try:\n')
    body=slice1(prior,'\n        try:\n            A=E["Chart"](K,t,r,Y)', '\n\n        ell=next(')
    s="def get_lower(E,F):"+setup+"\n"+indent(dedent(body),"    ")+"\n"
    s+="    return A,K,t,r,Y,H,I,old,P,U\n"
    ns={"need":need,"Open":Open}
    exec(compile(s,"<pinned fixed 3c01 lower guards>","exec"),ns)
    A,K,t,r,Y,H,I,Pi,P,U=ns["get_lower"](E,F)
    need(A.x10==Y and A.d5(t)==K.zero and A.d5(2*t)==K(42),"literal scale/tenth")
    rows=A.init_rows([])[:3]
    need(E["det"]([[a(Y) for a in row[:-1]]for row in rows],K.one)!=K.zero,
         "true original tenth pivot")
    need(U.degree()==3 and U(K.zero)!=K.zero,"old raw degree / original U(0) unit")
    x=A.x
    Psi=A.phi(x)
    Theta=(x-K.one/t)*Psi

    def ints(p):
        def cv(c):
            v=c.rep.to_list()
            need(len(v)<=1,"ground-only coefficient")
            a=int(v[0])%61 if v else 0
            need(K(a)==c,"coefficient transport")
            return a
        return tuple(cv(p.get((i,),K.zero)) for i in range(p.degree()+1))

    wires=tuple(map(ints,(H,I,Pi,P,U,Psi,Theta)))
    print("3c01 raw lower wires",dumps(dict(zip(("H","I","Pi","P","Uraw","Psi","Theta"),wires)),
                                     sort_keys=True,separators=(",",":")),flush=True)
    return wires


def engines():
    r=read(RANK,"replay.py",RSHA)
    cut="\ndef read_pol(a,f,O):\n"
    check(r.count(cut)==1,"rank helper endpoint")
    rank={"__name__":"_rank_helpers"}
    exec(compile(r.split(cut,1)[0],"<pinned rank-field and kernel helpers>","exec"),rank)
    s=read(REPEAT,"replay.py",SSHA)
    two={"want":need}
    exec(compile(slice1(s,"\ndef solve2(mat,rr,ff,O):","\ndef case("),
                 "<pinned two RHS solve only>","exec"),two)
    return rank["B"],rank["trim"],rank["kernel"],two["solve2"]


def gates(wires):
    O,trim,kernel,solve2=engines()
    H,I,Pi,P,U,Psi,Theta=wires
    check([len(x) for x in wires]==[6,3,7,6,4,8,9],"transport shapes")
    lift=lambda v:v%61
    pol=lambda v:trim(v,0)
    X=(0,1)
    X2=(59,1)
    fixed=(-1,20,-120,300,-330,132)
    need(P==tuple(lift(-4*a*pow(7,j,61)*O.inv(3*42%61))for j,a in enumerate(fixed))
         and Psi==(0,0)+tuple(lift(a*pow(7,j+2,61)*O.inv(j+2))for j,a in enumerate(fixed))
         and Theta==O.times(Psi,(lift(-O.inv(7)),1)),"fixed marker/primitive transport")
    need(Pi[-1]==1 and O.value(P,2)==lift(-4*O.inv(3)) and P[0] and P[-1] and U[0],
         "original fixed normalization units")

    def poly_cut(a,b,label):
        q,r=O.div(a,b)
        need(not r and O.times(q,b)==a,label)
        return q

    def at2(n):
        q=O.sub(n,O.scale(P,O.mul(O.value(n,2),O.inv(O.value(P,2)))))
        return poly_cut(q,X2,"exact filled factor")

    def reverse(p,n):
        need(len(p)<=n+1,"fixed homogeneous degree slot")
        ret=pol(O.at(p,n-j)for j in range(n+1))
        need(pol(O.at(ret,n-j)for j in range(n+1))==p,"fixed padded multiply-back")
        return ret

    UW=O.scale(reverse(U,4),O.inv(U[0]))  # lambda=0 only, no Uraw X^4 division
    need(len(UW)==5 and UW[-1]==1 and UW[0]==0 and UW[1]!=0,"true projective quartic shape")
    print("3c01 monic Uw",UW,"w=0 retained and simple",flush=True)
    L=at2(Psi)
    IP=O.times(I,P)
    cols=[(0,)*j+H for j in range(4)]+[IP,O.times(X,IP),O.times(I,L)]
    C=[O.rem(c,Pi)for c in cols]
    M=[[O.at(p,j)for p in C]for j in range(6)]
    piv,pminor,k=kernel(M,O)
    if k is None:
        print("3c01 OPEN all w: compressed unit rank unpaid",len(piv),"support",UW,
              "w=0 OPEN for both guards",flush=True)
        return
    C0=pol(k[:4])
    K0=O.plus(O.times(P,pol(k[4:6])),O.scale(L,k[6]))
    p0=poly_cut(O.plus(O.times(H,C0),O.times(I,K0)),Pi,"exact p0 cut")
    p0w=reverse(p0,2)
    rank_other=O.gcd(UW,p0w)
    paid=UW
    # Discard no bad-rank roots: remove those primary factors only from paid.
    for _ in range(4):
        g=O.gcd(paid,rank_other)
        if g==(1,):
            break
        paid=poly_cut(paid,g,"rank primary split")
    need(O.gcd(paid,rank_other)==(1,),"bounded primary split")
    bad=poly_cut(UW,paid,"bad rank complement")
    need(O.gcd(bad,paid)==(1,),"disjoint rank split")
    print("3c01 rank pivots",piv,"minor",pminor,"p0",p0,"p0w",p0w,
          "unpaid support",bad,"paid support",paid,"rank w=0",
          "OPEN" if O.at(bad,0)==0 else "PAID",flush=True)
    if paid==(1,):
        print("3c01 same-clock OPEN all w",UW,"w=0 OPEN; no rank-paid component",flush=True)
        return

    b=O.scale(O.times(X2,H),60)
    r1=(O.mul(b[0],O.inv(P[0])),O.mul(O.at(b,6),O.inv(P[-1])))
    p5=O.sub(b,O.times(P,r1))
    need(len(p5)<=6 and O.at(p5,0)==0,"original scalar input")
    S=pol((0,)+tuple(O.mul(a,O.inv(j+1))for j,a in enumerate(p5)))
    need(pol(O.mul(S[j],lift(j))for j in range(1,len(S)))==p5,"true scalar primitive")
    E=at2(S)
    nr=O.rem(O.times(I,E),Pi)
    rhs=[O.neg(O.at(nr,j))for j in range(6)]
    v,_,det=solve2([[a[j]for j in piv]for a in M],rhs,[0]*6,O)
    need(det==pminor,"same selected pivot")
    q=[0]*7
    for j,a in zip(piv,v):
        q[j]=a
    C3=pol(q[:4])
    K=O.plus(E,O.plus(O.times(P,pol(q[4:6])),O.scale(L,q[6])))
    R=poly_cut(O.plus(O.times(H,C3),O.times(I,K)),Pi,"particular pure output cut")
    need(len(R)<=3,"particular quotient cap")
    F3=poly_cut(O.sub(O.times(C3,p0),O.times(R,C0)),I,"exact I deflation")
    need(len(F3)<=4 and O.times(Pi,F3)==O.sub(O.times(C3,K0),O.times(C0,K)),
         "true cubic and independent multiply-back")
    Fw=reverse(F3,3)
    rep=O.gcd(paid,Fw)
    still=O.times(bad,rep)
    need(not O.rem(UW,still),"remaining support divides full quartic")
    print("3c01 F3",F3,"F3w",Fw,"rank-paid same-clock support",rep,
          "all remaining same-clock support",still,"same-clock w=0",
          "OPEN" if O.at(still,0)==0 else "EXCLUDED",flush=True)
    print("3c01 full rank-nine guard","PAID" if bad==(1,) else "OPEN",
          "full true X12=X11","EMPTY" if still==(1,) else "OPEN",flush=True)


def main():
    check(__debug__,"original guard asserts must be enabled")
    setrlimit(RLIMIT_CPU,(9,11))
    setrlimit(RLIMIT_AS,(768<<20,768<<20))
    try:
        gates(lower())
    except Open as err:
        print("3c01 OPEN",str(err),flush=True)


if __name__=="__main__":
    main()
