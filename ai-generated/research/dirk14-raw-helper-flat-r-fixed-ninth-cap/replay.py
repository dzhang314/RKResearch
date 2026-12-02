#!/usr/bin/env python3
"""Three actual ninth receivers, independent W7 read residuals."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

P=Path(__file__).resolve().parents[1]/"dirk14-raw-helper-flat-r-w7-targets"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="1968dbe92ecae9940407662ac21968e90dd7240374ce938183dad4fdd8521d6d"
for x in m.read_text().splitlines():
    h,f=x.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("fixed_w7",P/"replay.py")
F=module_from_spec(spec)
spec.loader.exec_module(F)
q,ls,dot,near,sn=[getattr(F,x)for x in ["q","ls","dot","near","sn"]]
K,future,target,_=F.calculate(False)
eta,xi,w,Y,Q1,Q2,tar,cos,st,hs,gs,hp,b,H=[K[x]for x in (
    "eta","xi","w","Y","Q1","Q2","tar","cols8","stages","hs8","g8","hp","wgt","H8")]
O=q(0)
B=[
    [("-.0000001925","-.0000001924"),(".0000044618",".0000044620"),(".0058532",".0058535")],
    [(".0000052412",".0000052414"),(".0006317",".0006318"),(".0336947",".0336949")],
    [(".00012397",".00012399"),("-.0014538","-.0014535"),("-3.4068","-3.4065")],
]
assert len(future)==4 and len(b[8:])==3
for i,X in enumerate(future[:3]):
    v=X/eta
    bv=b[8+i]; hv=hp(X)/bv
    sn(hv)
    ys=[*[st[j]for j in (0,1,2,3,4,5,7)],v]
    hs9=[*hs,hv]; gs9=[*gs,O]
    cond=[[y**j for y in ys]for j in range(6)]+[gs9,[(y-w)*h for y,h in zip(ys,hs9)]]
    rhs=[tar(v,O,hv,Y**j)for j in range(6)]+[hv,hv*Q2(v)]
    a=ls(cond,rhs)
    for s0,t in zip(cond,rhs):near(dot(a,s0)-t)
    c=[*cos,bv];out=[O]*9
    for j,aa in zip([0,1,2,3,4,5,7,8],a):out[j]=eta*bv*aa/c[j]
    out[6]=eta*(bv*hv*Q1(v)-dot(out,[*H,hv*bv])/eta)/xi
    s=[*st,v]; H0=[*H,bv*hv]
    ng=[*K["G8"],O]
    near(dot(out,ng)/eta-bv*hv)
    near(dot(out,H0)/eta-bv*hv*Q1(v))
    near(dot(out,[h*(y-w) if j!=6 else O for j,(y,h)in enumerate(zip(s,H0))])/eta-bv*hv*Q2(v))
    for j in range(6):
        near(dot(out,[b*(eta*y)**j for b,y in zip(c,s)])-eta**(j+1)*bv*tar(v,O,hv,Y**j))
    sn(out[6]);sn(out[8])
    D6=dot(out,[b*(eta*y)**6 for b,y in zip(c,s)])-bv*X**7/7
    MY2=dot(out,[y*y*h for h,y in zip(H0,s)])
    MV=out[2]-out[7]
    for j,x in enumerate([D6,MY2,MV]):
        F.F.bound(x-target[j][i],*B[i][j])
    print("Filler %d: original P5+g+shifted and first helper tap paid; all three independent W7 residuals strict."%(i+1))
print("No actual ninth for the fixed restored scalar/shape fixture; scalar D6 excludes all three.")
