#!/usr/bin/env python3
"""All possible eighth receivers of the fixed certified grade-flat scalar root."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path

R=Path(__file__).resolve().parent.parent/"dirk14-raw-helper-flat-r-scalar"
M=R/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="c543d928e21589c02eabaf7a9fd5c9db83cb5bb3e934af0b39d85e3935ad74b4"
for a in M.read_text().splitlines():
    h,p=a.split(maxsplit=1)
    assert sha256((R/p).read_bytes()).hexdigest()==h
s=spec_from_file_location("actual_scalar",R/"replay.py")
c=module_from_spec(s)
s.loader.exec_module(c)
H=c.main(False)
q,ls,dot=c.q,c.ls,c.dot
r,eta,hh,yy,w,gh,Y,allx,wgt,hp,Q2,T,h5,tar=[H[k]for k in (
    "r","eta","hh","yy","w","gh","Y","allx","wgt","hp","Q2","T","h5","tar")]
b=hp(allx[1])/wgt[1]
R=h5.integral()(r)+b*T(h5)(r)
c.bound(R,"-.005451","-.005450")
print("Immediate actual r return: strict nonzero pooled original M5 residual, independently of live individual shares.")
intervals=[(".02538",".02539"),("-.003341","-.003340"),(".41279",".41281")]
assert len(allx[8:])==len(intervals)==3
for i,((l,h),X) in enumerate(zip(intervals,allx[8:]),8):
    v=X/eta
    hv=hp(X)/wgt[i]
    c.sn(hv)
    Y1=[*yy,v];hh1=[*hh,hv];gg1=[*gh,q(0)]
    A=[[y**j for y in Y1]for j in range(6)]+[gg1]
    b0=[tar(v,q(0),hv,Y**j)for j in range(6)]+[hv]
    row=ls(A,b0)
    for rr,u in zip(A,b0):c.near(dot(row,rr)-u)
    e=dot(row,[h*(y-w)for h,y in zip(hh1,Y1)])-hv*Q2(v)
    c.bound(e,l,h)
print("All three possible separated fillers fail the strict original shifted invariant after the actual P5+g square.")
print("No chronological eighth for this fixed scalar and seven-row fixture; no W7 claim.")
