#!/usr/bin/env python3
"""Two original covectors on the whole two-dimensional tail-zero band."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

P=Path(__file__).resolve().parents[1]/"dirk14-raw-helper-flat-r-w7-targets"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="1968dbe92ecae9940407662ac21968e90dd7240374ce938183dad4fdd8521d6d"
for x in m.read_text().splitlines():
    h,f=x.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("base_eight",P/"replay.py")
S=module_from_spec(spec)
spec.loader.exec_module(S)
# Only the already verified earlier literal data is used; the
# value of none of the fixed U targets enters this calculation.
K=S.F.main(False);fu=[*K["rr"],K["allx"][7]]
q,ls,dot,near= S.q,S.ls,S.dot,S.near
eta,xi,w,Y,Q1,Q2,tar,cos,st,hs,gs,hp,b,H,M,so=[K[x]for x in (
    "eta","xi","w","Y","Q1","Q2","tar","cols8","stages","hs8","g8","hp","wgt","H8","raw8","so")]
O=q(0)
guard=[("5.800e-15","5.802e-15"),("1.720e-13","1.724e-13"),("-1.739e-12","-1.736e-12")]
for i,X in enumerate(fu[:3]):
    v=X/eta;bv=b[8+i];hv=hp(X)/bv
    ys=[*[st[j]for j in (0,1,2,3,4,5,7)],v]; hs9=[*hs,hv];gs9=[*gs,O]
    A=[[y**j for y in ys]for j in range(6)]+[gs9,[(y-w)*h for y,h in zip(ys,hs9)]]
    rhs=[tar(v,O,hv,Y**j)for j in range(6)]+[hv,hv*Q2(v)]
    a=ls(A,rhs)
    for cc,y in zip(A,rhs):near(dot(a,cc)-y)
    c=[*cos,bv];out=[O]*9
    for j,x in zip([0,1,2,3,4,5,7,8],a):out[j]=eta*bv*x/c[j]
    out[6]=eta*(bv*hv*Q1(v)-dot(out,[*H,hv*bv])/eta)/xi
    s=[*st,v];H0=[*H,bv*hv]
    MM=[*[r+[O]for r in M],out];Xs=[eta*y for y in s]
    d6=[dot(row,[p*x**6 for p,x in zip(c,Xs)])-p*x**7/7 for row,p,x in zip(MM,c,Xs)]
    MY2=[dot(row,[y*y*h for y,h in zip(s,H0)])for row in MM]
    Q=(Y-1)*(Y-(1-so))
    for j,y in enumerate(fu):
        if i!=j:Q*=Y-y
    A=[[dot(v,[Q(x)*x**k for x in Xs])for k in range(2)]for v in [d6,MY2]]
    m=A[0][0]*A[1][1]-A[0][1]*A[1][0]
    S.F.bound(m,*guard[i])
    print("Literal ninth filler %d: its two original high covectors have a strict rank-two tail-hull minor."%(i+1))
print("No four-dimensional restored band inside B2 P4 can repair these fixed rows and scalar data.")
