#!/usr/bin/env python3
"""Held fixed 3c01 raw quartic / projective pair/trace match; no other inputs."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(9,11))
resource.setrlimit(resource.RLIMIT_AS,(768 << 20,768 << 20))
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
LOWER="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
MID="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-nonzero-trace-joint-match-selector-typed-coefficients"
MATCH="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-joint-match-p61-selector"
JOINT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-joint-three-form-p61-selector"
CSHA="6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791"
LSHA="509bb5d332b5b31f2df3bc267868e318e499c4a9512f56eb94b1dcfac8d65a04"
MSHA="bce7f368c2c8be2e9e8f12c30d786c2496d8db994a95fe6cbd9eb63c255be3bf"
GSHA="6709e0a6910084319aaf37826a2daa5177b774dea78cd7d824662204f1df7b3b"
JREC="ad92b53e38b043985cacae632ba0498e485e30fdc770383353bab63d83e9447c"
LREC="59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d"

class Open(Exception):
    pass

def need(a,b):
    if not a:
        raise Open(b)

def read(slug,name,digest):
    path=Path(__file__).resolve().parent.parent/slug/name
    with path.open("rb") as f:
        b=f.read(32769)
    assert len(b)<=32768 and sha256(b).hexdigest()==digest
    return b.decode("utf-8")

def segment(s,a,b):
    assert s.count(a)==s.count(b)==1 and s.index(a)<s.index(b)
    return s[s.index(a):s.index(b)]

def inputs():
    j=read(JOINT,"receipt.txt",JREC)
    l=read(LOWER,"receipt.txt",LREC)
    assert j.splitlines().count("factor 3c01 degree 1 multiplicity 1 affine-rank 1 detail [05:03]/- finite-gcd-degree 1 infinity 0 drops - OPEN")==1
    assert l.splitlines().count("OPEN 3c01 original old/tenth/eleventh Chart guard unpaid")==1
    s=read(CHART,"replay.py",CSHA)
    cut="\nfrom pathlib import Path"
    assert s.count(cut)==1
    orig="    assert U.degree()==4\n    self.U=U.monic()\n"
    repl="    assert U.degree()<=4\n    self.Uraw=U\n"
    assert s.count(orig)==1
    env={}
    exec(compile(s.split(cut,1)[0].replace(orig,repl),
                 "original lower Chart with only raw U retention","exec"),env)

    s=read(MID,"replay.py",MSHA)
    G={"need":need,"combinations":combinations}
    exec(compile(segment(s,"def inverse(a,b):\n","\ndef field_check("),
                 "pinned typed rank helpers only","exec"),G)

    s=read(LOWER,"replay.py",LSHA)
    F={"need":need,"compose":G["compose"],"inverse":G["inverse"]}
    h=segment(s,"    # Independent literal secant/head read,",
              "    need(H(one)==I(one)")
    v=segment(s,"    # Z is the physical variable.",
              "\n    def wp(g):")
    exec(compile("def pay_head(A,K,t,r,Y,gcd):\n"
                 "    x,R=A.x,A.R\n    one,zero=K.one,K.zero\n"+h+
                 "def trace(A,K,t,H,P,gcd):\n"
                 "    x,R=A.x,A.R\n    one,zero=K.one,K.zero\n"+v+
                 "\n    return E,Theta,e2\n","pinned independent heads and uncanceled trace","exec"),F)

    s=read(MATCH,"replay.py",GSHA)
    v=segment(s,"    # Fixed coefficient C6*","    er = Y.from_dict(")
    assert v.count("for p in (x*x,-x,R.one):")==1
    v=v.replace("for p in (x*x,-x,R.one):","for p in (R.one,-(x-ell),(x-ell)**2):")
    W={"combinations":combinations,"inv":G["inverse"]}
    exec(compile("def minors(E,G,K,R,x,t,H,I,old,P,Theta,ell):\n"
                 "    one,zero=K.one,K.zero\n"+v+"    return gates,Y,rho\n",
                 "pinned literal minors with only projective pair input changed","exec"),W)
    return env,G,F,W

def main():
    E,G,F,W=inputs()
    q=E["Poly"].from_dict({(0,):60,(1,):1},(E["symbols"]("rbar"),),domain=E["GF"](61))
    assert q.is_monic and q.is_irreducible
    K=E["Ext"](q)
    one,zero=K.one,K.zero
    t,r,Y=K(7),K.generator,K(5)/K(3)
    assert r==K(1) and Y==K(22)
    try:
        try:
            A=E["Chart"](K,t,r,Y)
        except (AssertionError,ZeroDivisionError) as err:
            raise Open("an original lower guard other than monic U is unpaid") from err
        x,R=A.x,A.R
        H,I,old,P,U=A.H11,A.D11,A.old11,A.P,A.Uraw
        gcd=E["pgcd"]
        need(H.degree()==5 and I.degree()==2 and gcd(H,I).degree()==gcd(old,I).degree()==0
             and old.degree()==6 and old[6,]==one and gcd(old,old.diff(x)*x*(x-2)).degree()==0,
             "original lower profile/degrees or old labels")
        need(P(one)==A.m(one)==zero and P(2*one)==-4*one/3,"literal/filled marker values")
        F["pay_head"](A,K,t,r,Y,gcd)
        need(H(one)==I(one) and (H-A.f(x)*I)%A.Q==0 and (H-A.VT*I)%A.T==0
             and H(Y)==I(Y)*A.v10,"original lower contact rows")
        need(old*U==A.square(H,I),"raw exact old-factor divide-back")
        need(U!=0,"raw quartic identically zero after reduction")
        need(U.degree()<4,"known raw leading drop not reproduced")

        ell=next((K(i) for i in range(5) if U(K(i))!=zero),None)
        need(ell is not None,"no unit homogeneous move")
        # x now denotes w. Pad at true degree four before transforming.
        UW=sum((x**(4-i)*(1+x*ell)**i*U.get((i,),zero) for i in range(5)),R.zero)
        need(UW.degree()==4 and UW[4,]==U(ell) and U(ell)!=zero,"transformed true quartic leader")
        UW=UW.monic()
        print("3c01 raw reduced degree",U.degree(),"chosen lambda",
              next(i for i in range(5) if K(i)==ell),"transformed monic degree",UW.degree(),flush=True)
        trace,Theta,e2=F["trace"](A,K,t,H,P,gcd)
        need(trace!=0,"plain trace reduction is zero")
        gates,Yring,rho=W["minors"](E,G,K,R,x,t,H,I,old,P,Theta,ell)
        ET=Yring.from_dict(dict(trace))
        S,M=G["pair_ops"](UW,K)
        out={}
        if ET.degree()>0:
            fin,rem=divmod(ET,gcd(ET,ET.diff(rho)))
            assert rem==0 and 1<=fin.degree()<=2
            out["finite"]=G["remaining_rank"](gates,S,M,K,rho,fin.monic())
        if e2==zero:
            out["infinity"]=G["remaining_rank"](gates,S,M,K,rho)
        assert out
        empty=all(a[0]==a[1] for a in out.values())
        print("3c01 reduced trace degree",ET.degree(),"projective ranks",out,
              "EMPTY paid only" if empty else "OPEN projective match support",flush=True)
    except Open as err:
        print("OPEN 3c01",str(err),flush=True)
    print("No inference on other residue factors or on a characteristic-zero U leader drop",flush=True)

if __name__=="__main__":
    main()
