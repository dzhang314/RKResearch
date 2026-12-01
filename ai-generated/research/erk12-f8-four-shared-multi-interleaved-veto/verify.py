"""Exact causal-transversal and two innovation identities for the multi-interleaved scope."""
import os, runpy
from pathlib import Path
from hashlib import sha256
import sympy as S
prev=Path(os.environ.get("RK_ONE_INTERLEAVED_PACKET",
            str(Path(__file__).resolve().parent.parent/"erk12-f8-four-shared-interleaved-independent-veto")))
assert sha256((prev/"MANIFEST.sha256").read_bytes()).hexdigest()=="75cd61e041b7da4ad67d4c47dc1d7fc47aab51eb73d4597235417e9754987c6b"
assert sha256((prev/"verify.py").read_bytes()).hexdigest()=="22950fe0210c29767ea246cc4bca3dd277e5248b66be367059c735ca6130bae0"
def eq(f,g=0):
    assert S.cancel(f-g)==0
p,t,v,s,r,Y=S.symbols("p t v s r Y")
bp,bt,bv,bs,br=S.symbols("Rp Rt Rv Rs Rr")
zp=lambda x,b:b*(t-x)/(bp*(t-p))
zt=lambda x,b:b*(x-p)/(bt*(t-p))
pp=(p,t,v)
cc=[bs*S.prod((s-z)/(y-z) for z in pp if z!=y)/b
    for y,b in zip(pp,(bp,bt,bv))]
fp,ft,fv,fs=S.symbols("f_p f_t f_v f_s")
D=fs-sum(a*b for a,b in zip(cc,(fp,ft,fv)))
phi=sum(a*(s-y)*b for a,y,b in zip(cc,pp,(fp,ft,fv)))
Ds=fs-zp(s,bs)*fp-zt(s,bs)*ft
Dv=fv-zp(v,bv)*fp-zt(v,bv)*ft
eq(Ds,D+phi/(s-v))
eq(Dv,phi/(cc[2]*(s-v)))
q=Y*(Y-p)*(Y-t)/(r*(r-p)*(r-t))
eq(q.subs(Y,p));eq(q.subs(Y,t));eq(q.subs(Y,r),1)
phi0q=q.subs(Y,r)/(br*(r-p)*(r-t))
eq(phi0q,1/(br*(r-p)*(r-t)))
I,H,jtap,mu=S.symbols("I H tap mu")
# Original r coefficient is I+H-jtap, where H=Theta_i(e_r).
# The causal equality I+H-jtap=0 gives T_i(q_r)=-I+jtap=H.
eq((-I+jtap)-H,-(I+H-jtap))
print("two true innovations have the same kernel as D,phi; actual r-null columns give the transversal")
runpy.run_path(str(prev/"verify.py"))
