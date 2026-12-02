#!/usr/bin/env python3
"""Original candidate ninth after a fresh eighth; no scalar-only shortcuts."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from hashlib import sha256
import inspect
import runpy

R=Path(__file__).resolve().parents[1]
P=R/"dirk14-raw-helper-flat-r-fresh-eight"
pins={
    P.name:"1c0c60f4546b205f7f901ee0e4a270ef930bbf4a8ca50f3fa5b32a0d82ea55a1",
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
spec=spec_from_file_location("actual_fresh_eight",P/"replay.py")
E=module_from_spec(spec); spec.loader.exec_module(E)
q,sn,near,ls,dot,arb_poly,arb_mat=[getattr(E,n)for n in
       ("q","sn","near","ls","dot","arb_poly","arb_mat")]

def data():
 K=E.main(False)
 eta=K["eta"]; r=K["r"]; b=K["wgt"]; Xs=[eta*y for y in K["stages"]]
 future=[eta*r,*K["rr"][1:],K["allx"][7]]
 old=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
 a,s=K["ao"],K["so"]
 def rz(p,lo,hi,d):
    assert (lo,hi)==("1.54","1.555")
    return old["root"](p,"1.45090","1.45092",82)
 src=inspect.getsource(old["old_guard"])
 assert src.count("    return z\n")==1
 e={**old["old_guard"].__globals__,"root":rz}
 exec(compile(src.replace("    return z\n","    return z,z7\n"),"<pinned U7 extraction>","exec"),e)
 _,Z7=e["old_guard"](a,s,K["rr"])
 U=[arb_poly(Z7[j]) for j in [2,20,22,45]]
 V=[[f((1-v)/s) for v in future]for f in U]
 W=[[f((1-v)/s) for v in Xs]for f in U]
 DD,HH=K["cols8"],K["H8"]
 D6=[dot(row,[p*x**6 for p,x in zip(DD,Xs)])-p*x**7/7
        for row,p,x in zip(K["raw8"],DD,Xs)]
 MY2=[dot(row,[y*y*p for y,p in zip(K["stages"],HH)]) for row in K["raw8"]]
 MV=[row[2] for row in K["raw8"]]
 target=[ls(V,[-dot(v,ww)for v in W])for ww in [D6,MY2,MV]]
 return K,future,V,W,target

def rows():
 K,future,V,W,target=data(); O=q(0)
 eta,xi,w,Y,Q1,Q2,tar,cos,st,hs,gs,hp,b,H,M,so=[K[x]for x in (
    "eta","xi","w","Y","Q1","Q2","tar","cols8","stages","hs8","g8","hp","wgt","H8","raw8","so")]
 Xs=[eta*y for y in st]
 p3=[0,1,2,3,4,5,7,8]
 prevs=[
       (dot(M[2],[p*y**5 for p,y in zip(cos,st)])/(eta*cos[2])
         -tar(st[2],O,hs[2],Y**5)),
       (dot(M[2],[(y-w)*h if i!=6 else O for i,(y,h) in enumerate(zip(st,H))])/(eta*cos[2])
         -hs[2]*Q2(st[2]))
 ]
 for aa in prevs:sn(aa)
 for i,X in enumerate(future[:3]):
    v=K["r"] if i==0 else X/eta
    bv=b[1]/2 if i==0 else b[8+i]; hv=K["hr2"] if i==0 else hp(X)/bv
    sn(hv)
    ys=[*[st[j]for j in (0,1,2,3,4,5,7)],v]
    hs9=[*hs,hv]; gs9=[*gs,O]
    A=[[y**j for y in ys]for j in range(6)]+[gs9,[(y-w)*h for y,h in zip(ys,hs9)]]
    rhs=[tar(v,O,hv,Y**j)for j in range(6)]+[hv,hv*Q2(v)]
    if i==0:rhs[5]-=prevs[0];rhs[7]-=prevs[1]
    a=ls(A,rhs)
    for aa,bb in zip(A,rhs):near(dot(a,aa)-bb)
    c=[*cos,bv];out=[O]*9
    for j,aa in zip(p3,a):out[j]=eta*bv*aa/c[j]
    out[6]=eta*(bv*hv*Q1(v)-dot(out,[*H,hv*bv])/eta)/xi
    s=[*st,v]; H0=[*H,bv*hv]
    ng=[*K["G8"],O]
    near(dot(out,ng)/eta-bv*hv)
    near(dot(out,H0)/eta-bv*hv*Q1(v))
    near(dot(out,[h*(y-w) if j!=6 else O for j,(y,h)in enumerate(zip(s,H0))])/eta-bv*rhs[7])
    for j in range(6):
        near(dot(out,[b*(eta*y)**j for b,y in zip(c,s)])-eta**(j+1)*bv*rhs[j])
    MM=[*[r+[O]for r in M],out];X9=[*Xs,X]
    D6=[dot(row,[p*x**6 for p,x in zip(c,X9)])-p*x**7/7 for row,p,x in zip(MM,c,X9)]
    MY2=[dot(row,[y*y*p for y,p in zip(s,H0)]) for row in MM]
    MV=[row[2]-(row[8] if i==0 else O)for row in MM]
    Q=(Y-1)*(Y-(1-so))
    for j,y in enumerate(future):
        if i!=j:Q*=Y-y
    assert Q.degree()==5
    B=[[dot(v,[Q(x)*x**k for x in X9])for k in range(2)]for v in [D6,MY2,MV]]
    d=[B[j][0]*B[k][1]-B[j][1]*B[k][0]for j,k in [(0,1),(0,2),(1,2)]]
    rr=[f[-1]-t[i]for f,t in zip([D6,MY2,MV],target)]
    yield locals()


if __name__=="__main__":
 boxes=[
   [("1.0475e-5","1.0476e-5"),("-.004213","-.004212"),("-1.7936","-1.7935")],
   [("-8.505e-7","-8.503e-7"),("-5.574e-5","-5.573e-5"),(".0026971",".0026973")],
   [("-.00041980","-.00041977"),("-.025450","-.025447"),("2.0724","2.0727")],
 ]
 hull=[("-3.263e-15","-3.260e-15"),("6.874e-16","6.880e-16"),("3.028e-14","3.031e-14")]
 n=0
 for d in rows():
    i=d["i"]; n+=1
    E.bound(arb_mat(d["V"]).det(),"-1.8801e-8","-1.8797e-8")
    for aa in [d["out"][8],d["out"][6],d["K"]["hr2"]-d["K"]["hr"],d["bv"],d["K"]["r"]-d["w"]]:
        sn(aa)
    for a0,t in zip(d["rr"],boxes[i]):E.bound(a0,*t)
    E.bound(d["d"][0],*hull[i])
    print(("r return","middle filler","upper filler")[i]+": actual low square and original marked inputs paid, three strict W7 mismatches, strict two-column tail minor.")
 assert n==3
 print("No literal ninth in the fixed fresh-eight restored frame, even for an arbitrary four-dimensional U in B2 P4 and any live split of r.")
