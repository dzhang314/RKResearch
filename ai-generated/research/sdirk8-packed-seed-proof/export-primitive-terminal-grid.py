#!/usr/bin/env python3
"""Generate the exact C0*E0 primitive terminal observation, not the E readout.

Usage: export-primitive-terminal-grid.py DATA.lean C_DATA.lean [--c-core PATH]
The default emits an untracked Lean data module. Optional --summary reports the
offline legacy and grid audit, --gate 0..4 emits only a small replay module,
and --complete emits the final conditional-root theorem. No network or writes.
"""
import argparse
import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from flint import ctx, fmpz_poly as Z

DATA_PIN="c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c"
C_DATA_PIN="2f48f537a4fd9b7a904c748b5460d2feb467134636b4c923ecedb4fc2730f8f3"
C_EXPORT_PIN="d600685ff5d574f72af704511451037a591da298a8287eb630d2fe15e9c4072f"
ARM_PIN="c4fd4b46ad7a15cf2bb9dcb94d4dd315dcb05516a5410fb6f9aa86d34d40afe2"
E_PIN="db0746a71834900ae86e0ce6ca5e4434efc737e1c75947b9e19752572ec20a04"
Q_PIN="f72ddd088b722eaca9a6ea4ccbba9fd3f226d0c01ed3937e43bcf7d1d65b5deb"
T_PIN="2acb8e32fb99682e7dad6f6c11c912c834d6767267642a393ed9dfc39d174358"
NS="RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveCTerminal"
LO=(-27,-16,-5,6,17)

if not __debug__:
    raise RuntimeError("do not use Python -O")
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
ctx.threads=1

def sha(b):
    return hashlib.sha256(b).hexdigest()

def import_exact(path,pin):
    raw=path.read_bytes()
    assert sha(raw)==pin
    env={"__name__":"_pinned_sd8_terminal_import","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),env)
    return env

def int_horner(p,x):
    y=0
    bits=0
    for a in reversed(list(p)):
        t=x*y
        y=int(a)+t
        bits=max(bits,abs(t).bit_length(),abs(y).bit_length())
    return y,bits

def make(data,cdata,c_core,arm_core):
    C=import_exact(c_core,C_EXPORT_PIN)
    A=import_exact(arm_core,ARM_PIN)
    norm,split,seed=A["norm"],A["split"],A["seed"]
    fp,mag=C["fingerprint"],C["magnitude"]
    raw=data.read_bytes();cc=cdata.read_bytes()
    assert sha(raw)==DATA_PIN and sha(cc)==C_DATA_PIN
    txt,ctxt=raw.decode(),cc.decode()
    P,D,_=A["inputs"](data)
    assert P.degree()==28 and P[28]==1
    c0=Z(ast.literal_eval(re.search(r"^def groupedResidue : ZP := (\[[^]]+\])",ctxt,re.M)[1]))
    gc=math.prod(int(re.search(r"^def "+n+r" : Int := (\d+)$",ctxt,re.M)[1])
                  for n in ("groupedCommon","groupedLocal"))
    assert fp(c0)==C["PRIMITIVE_C"] and fp(gc*c0)==C["FULL_C"] and sha(mag(gc))==C["CONTENT_C"]
    da,a=seed(txt,"aSeed");dm,m=seed(txt,"mSeed")
    Dl,ld=seed(txt,"lambdaSeed");Du,ud=seed(txt,"groupInverse")
    for d,p in ((da,a),(dm,m),(Dl,ld),(Du,ud)):
        assert d>0 and math.gcd(d,*(int(x) for x in p))==1

    one=Z([1]);zero=Z([])
    def mul(x,y):
        return x*y%P
    def prod(xs):
        p=one
        for x in xs:
            p=mul(p,x)
        return p
    def nodal(xs):
        p=[one]
        for x in xs:
            p=[-mul(x,p[0])]+[a-mul(x,b) for a,b in zip(p,p[1:])]+[p[-1]]
        return p

    z=Z([0,D//13]);ad=(D//da)*a;md=(D//dm)*m
    X=[Z([D]),Z([4*D]),Z([7*D]),ad,md]
    X+= [z-x for x in X[::-1]]
    t=[2*x-z for x in X[:5]]
    v=[mul(x,x) for x in t]
    # Independent of the common-coefficient Horner DAG: construct the
    # four-excluded centered-factor polynomial separately at each label.
    Q=[]
    for i in range(5):
        cf=nodal(v[:i]+v[i+1:])
        assert len(cf)==5
        S=sum((k*mul(u,z**(2*j)) for j,(k,u) in enumerate(zip((315,105,63,45,35),cf))),zero)
        Q.append(Dl*S+80640*D**8*ld)
    ell=17*ad-54*D
    delta=-54*prod(ad-k*D for k in (1,4,7))
    ad2=mul(ad,ad);ad3=mul(ad2,ad)
    oldH=18*D**2-15*D*ad+2*ad2
    oldF=-540*D**3+990*D**2*ad-285*D*ad2+20*ad3
    assert delta==-oldF-mul(ell,oldH)
    F=prod(Q+[ell,delta]);gf,f0=split(F)
    gu,u0=split(ud)
    kl,e0=split(mul(f0,u0))
    ge=gf*gu*kl
    assert mul(F,ud)==ge*e0 and fp(e0)==E_PIN

    # Actual legacy RHS and the older uncentered per-stage numerators.
    legacyD=[];legacyW=[]
    for i,x in enumerate(X[:5]):
        xs=X[:i]+X[i+1:]
        legacyD.append(prod(x-u for u in xs))
        M=sum(((2520//(j+1))*mul(p,z**j) for j,p in enumerate(nodal(xs))),zero)
        W=2*D*Dl*M+2520*D**9*mul(t[i],ld)
        assert 32*W==D*mul(t[i],Q[i])
        legacyW.append(W)
    assert gc*c0==4**20*mul(prod(t),prod(legacyD))
    old_tau=(D**9)**5*(5040*D**10*Dl)**5*(6*D)*(30*D**3)*Du
    tau=4**20*D**45*(161280*D**9*Dl)**5*(6*D)*(30*D**3)*Du
    assert prod(legacyD+legacyW+[ell,delta,ud])==Z([old_tau])
    assert D**5*tau==4**20*32**5*old_tau
    t0,remain=divmod(tau,gc*ge)
    assert t0>0 and remain==0 and gc*ge*t0==tau and sha(mag(t0))==T_PIN
    q,r=divmod(c0*e0-t0,P)
    assert not r and c0*e0-t0==P*q and fp(q)==Q_PIN
    assert c0.degree()==e0.degree()==27 and q.degree()==26
    assert max(c0.degree()+e0.degree(),P.degree()+q.degree())==54

    blocks=[]
    for lo in LO:
        reads=[0]*4;peak=0
        for x in range(lo,lo+11):
            rows=[int_horner(f,x) for f in (c0,e0,P,q)]
            reads=[max(a,b[1]) for a,b in zip(reads,rows)]
            c,e,Px,qx=[b[0] for b in rows]
            lhs,rhs=c*e,Px*qx
            assert lhs-t0==rhs
            peak=max(peak,abs(lhs).bit_length(),abs(rhs).bit_length(),abs(lhs-t0).bit_length())
        blocks.append(dict(lo=lo,hi=lo+10,horner_peak_bits=reads,integer_peak_bits=peak))
    assert max(b["integer_peak_bits"] for b in blocks)==10867

    # Future E attachment can use the same 55 points; this quotient is
    # not emitted or claimed to have a native proof in the terminal packet.
    eq,r=divmod(f0*u0-kl*e0,P)
    assert not r and f0*u0-kl*e0==P*eq
    attach_peak=0
    for x in range(-27,28):
        f,u,e,p,vq=(int_horner(b,x)[0] for b in (f0,u0,e0,P,eq))
        assert f*u-kl*e==p*vq
        attach_peak=max(attach_peak,*(abs(w).bit_length() for w in (f*u,kl*e,p*vq)))
    summary=dict(
        C0=fp(c0),E0=fp(e0),Q=fp(q),tau0=sha(mag(t0)),C_content=sha(mag(gc)),E_content=sha(mag(ge)),
        bounds=dict(l1_bits=[norm(p).bit_length() for p in (c0,e0,P,q)],tau0_bits=t0.bit_length()),
        blocks=blocks,
        attachment=dict(F0_l1_bits=norm(f0).bit_length(),U0_l1_bits=norm(u0).bit_length(),
                        scale_bits=kl.bit_length(),Q_l1_bits=norm(eq).bit_length(),Q_sha256=fp(eq),
                        max_integer_bits=attach_peak,degree_sum=f0.degree()+u0.degree()),
        witnesses=dict(legacy_raw_product=True,centered_to_legacy_scalar=True,integer_grid_only=True))
    return e0,q,t0,summary

def data_lean(e0,q,t0):
    def ls(p,n):
        return "[\n  "+",\n  ".join(str(int(p[i])) for i in range(n))+"\n]"
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Generated primitive terminal witness; no factor readout or reciprocal. -/
namespace {NS}.Data

open IntegerPolyRootReplay

def e0 : ZP := {ls(e0,28)}

def quotient : ZP := {ls(q,27)}

def tau0 : Int := {t0}

end {NS}.Data
""".encode("utf-8")

def gate(i):
    lo=f"({LO[i]})" if LO[i]<0 else str(LO[i])
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyGridObservation
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SDIRK8PrimitiveCData
public import RKCert.ReviewedNative.SDIRK8PrimitiveTerminalData

public section

namespace {NS}
open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block_{i}_checked :
    check PrimitiveC.groupedResidue Data.e0 P Data.quotient [Data.tau0]
      ((List.range 11).map (fun k => {lo}+(Int.ofNat k))) = true := by
  decide +kernel

end {NS}
""".encode("utf-8")

def complete():
    imports="".join(f"public import TerminalGridGate{i}\n" for i in range(5))
    return f"""module

public import AuditSDIRK8PrimitiveTerminalGrid
{imports}
public section
namespace {NS}
open IntegerPolyRootReplay

private theorem e0_len : Data.e0.length ≤ 28 := by decide +kernel
private theorem q_len : Data.quotient.length ≤ 27 := by decide +kernel

/-- Primitive terminal arithmetic only. No identification of Data.e0 with
the actual weight factors or actual reciprocal is asserted here. -/
theorem terminal_read_checked {{K : Type*}} [CommRing K] {{x : K}} (root : eval P x = 0) :
    eval c0 x * eval Data.e0 x = (Data.tau0 : K) :=
  terminal_read_of_blocks root Data.e0 Data.quotient Data.tau0 e0_len q_len
    block_0_checked block_1_checked block_2_checked block_3_checked block_4_checked

end {NS}
""".encode("utf-8")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("data",type=Path)
    p.add_argument("c_data",type=Path)
    p.add_argument("--c-core",type=Path)
    p.add_argument("--arm-core",type=Path)
    o=p.add_mutually_exclusive_group()
    o.add_argument("--summary",action="store_true")
    o.add_argument("--gate",choices=range(5),type=int)
    o.add_argument("--complete",action="store_true")
    a=p.parse_args()
    if a.gate is not None:
        out=gate(a.gate)
    elif a.complete:
        out=complete()
    else:
        c=a.c_core if a.c_core is not None else Path(__file__).with_name("export-primitive-c.py")
        arm=a.arm_core if a.arm_core is not None else c.with_name("export-primitive-centered-arms.py")
        e,q,t,s=make(a.data,a.c_data,c,arm)
        out=(json.dumps(s,sort_keys=True,indent=2)+"\n").encode("ascii") if a.summary else data_lean(e,q,t)
    sys.stdout.buffer.write(out)

if __name__=="__main__":
    main()
