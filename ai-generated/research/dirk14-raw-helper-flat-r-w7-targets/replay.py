#!/usr/bin/env python3
"""Four genuine restored Z7 polynomial tests at the frozen moving-old eight."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import inspect
import runpy

R=Path(__file__).resolve().parents[1]
P=R/"dirk14-raw-helper-flat-r-moving-old-eight"
pins={
    P.name:"95afad8b7fa30ee0eaf560e329879d98a90f9de7c424aef65e983bc1767d0413",
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p=R/d; m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for v in m.read_text().splitlines():
        h,n=v.split(maxsplit=1)
        assert sha256((p/n).read_bytes()).hexdigest()==h

spec=spec_from_file_location("actual_eight",P/"replay.py")
F=module_from_spec(spec)
spec.loader.exec_module(F)
q,sn,near,ls,dot,arb_poly,arb_mat=[getattr(F,n)for n in
       ("q","sn","near","ls","dot","arb_poly","arb_mat")]

def calculate(report=False):
    old=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
    H0=F.main(False)
    a,s=H0["ao"],H0["so"]
    def rz(p,lo,hi,d):
        assert (lo,hi)==("1.54","1.555")
        return old["root"](p,"1.41592","1.41594",82)
    # Same canonical old proof, changing only the known new root
    # bracket and exposing its already generated z7 polynomial list.
    src=inspect.getsource(old["old_guard"])
    assert src.count("    return z\n")==1
    e={**old["old_guard"].__globals__,"root":rz}
    exec(compile(src.replace("    return z\n","    return z,z7\n"),"<pinned U7 extraction>","exec"),e)
    z0,Z7=e["old_guard"](a,s,H0["rr"])
    future=[*H0["rr"],H0["allx"][7]]
    eta=H0["eta"];Y=H0["stages"]; X=[eta*y for y in Y]
    raw=H0["raw8"]; h=H0["H8"]; b=H0["cols8"]
    old_input=lambda v:(1-v)/s
    indices=[2,20,22,45]
    U=[arb_poly(Z7[j]) for j in indices]
    A=[[f(old_input(v))for v in future]for f in U]
    d=arb_mat(A).det()
    F.bound(d,".0000017313",".0000017314")
    B=[[f(old_input(v))for v in X]for f in U]
    D6=[dot(row,[p*x**6 for p,x in zip(b,X)])-p*x**7/7
        for row,p,x in zip(raw,b,X)]
    MY2=[dot(row,[y*y*p for y,p in zip(Y,h)]) for row in raw]
    MV=[row[2]-row[7] for row in raw]
    target=[]
    for w in [D6,MY2,MV]:
        rhs=[-dot(v,w)for v in B]
        y=ls(A,rhs)
        for p,r in zip(A,rhs):near(dot(p,y)-r)
        target.append(y)
    boxes=[
        [(".00001624",".00001626"),("-.00026740","-.00026738"),
         (".00014030",".00014032"),(".0128893",".0128895")],
        [(".0022062",".0022064"),("-.0321780","-.0321776"),
         (".0149255",".0149260"),("1.32360","1.32365")],
        [("-.0135881","-.0135876"),(".1084988",".1084994"),
         (".1384050",".1384055"),("-2.49494","-2.49490")],
    ]
    for r,b0 in zip(target,boxes):
        for x,(a,b) in zip(r,b0):F.bound(x,a,b)
    if report:
        print("Actual old rooted residual indices 2,20,22,45 span the restored four-dimensional Z7 test.")
        print("Four remaining scalar receivers give strict determinant in (.0000017313,.0000017314).")
        print("Unique remaining W7 targets for D6, M(Y^2 H) and M V with all exact output-moment balances.")
        print("Only the conditional projected W7 assignments are solved; future forward restore and actual ninth not claimed.")
    return H0,future,target,A

if __name__=="__main__":
    calculate(True)
