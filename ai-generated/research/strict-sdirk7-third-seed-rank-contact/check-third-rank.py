#!/usr/bin/env python3
"""Exact finite-free obstruction for a missing A/A third seed.

No splitting in Z, no geometry of real root boxes, and no assumption
that the Q,P* gcd and another projected root are the same.
"""
from argparse import ArgumentParser
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path
from time import monotonic
import sympy as s
from flint import nmod_poly

PRIME=149

def upstream(research: Path):
    fp=research/'strict-sdirk7-eight-real-fourth-seam'/'check-fourth-seam.py'
    sp=spec_from_file_location('fourth_exact',fp)
    m=module_from_spec(sp)
    sp.loader.exec_module(m)
    return m

def make(research,supplied=None):
    M=upstream(research)
    U,V,Z=M.U,M.V,M.Z
    Q,P,F=M.causal_core()
    J=Q.resultant(P,'v')
    assert J==J.content()*Z**16*F or J==-J.content()*Z**16*F
    assert F.degrees()==(18,0,30)
    # Native reduced contact = Hermite Gram on the four true features.
    # Verifying this shorter representative yields z^4, not z^16.
    def features2(t):
        return (-2*t*t*(2*t-1),Z*t*(t-1)**2,
                -Z**2*(t-2)*(t-1)*(2*t-1),Z**3*(t-2)*(2*t*t-6*t+3))
    A,B=features2(U),features2(V)
    gram=((6300,12600,1260,105),(12600,24480,2340,180),
          (1260,2340,210,15),(105,180,15,1))
    bare4=sum(c*A[i]*B[j] for i,row in enumerate(gram) for j,c in enumerate(row))
    small=Q.resultant(bare4,'v')
    assert small==small.content()*Z**4*F or small==-small.content()*Z**4*F
    u,v,z=M.u,M.v,M.z
    h=lambda t: 4*t**3-12*t**2+3*t+2
    kap=lambda t: 1+2*t-t*t
    H2=lambda t,x: 2*t*t*(t-1)-2*t*(t-2)*(2*t-1)*x+(t-2)*(t-1)**2*x*x
    rank=lambda U,V,Z: H2(V,Z-1-U)-kap(U)*H2(V,Z-1)
    C=rank(U,V,Z)
    assert C.degrees()[1:]==(3,2) and h(V).degrees()[1:]==(3,0)
    # Fixed nominal v widths 3/3, even if individual evaluations drop.
    G=Q.resultant(C,'v')
    D=Q.resultant(h(V),'v')
    assert G.degrees()[2]<=24 and D.degrees()[2]<=18
    assert rank(U,M.ZK.constant(2),Z)==8*U*(U-2)
    assert rank(U,M.ZK.constant(1),Z)==2*U*((U-2)*(Z-1)-1)
    # The exact exceptional v=1 proof uses the genuine normalized Q
    # rather than the primitive integer-scaled Q table.
    q0,_=M.causal('A','A')
    quint=37*u**5-269*u**4+538*u**3-94*u**2-355*u-97
    assert s.cancel(720*(u-2)**4*q0.subs(v,1).subs(z,(u-1)/(u-2)))==s.expand((u-1)**2*quint)
    B=612*u**2-1617*u-614
    assert s.rem(16*quint,h(u),u)==3*B
    assert s.expand((185162436*u-521545473)*h(u)+
                    (-1210212*u**2+3841860*u-2197411)*B)==306119408
    assert (h(0),h(1),h(2))==(2,-3,-8)

    p=PRIME
    rr=[x for x in range(p) if h(x)%p==0]
    root_prod=nmod_poly([4],p)
    for a in rr: root_prod*=nmod_poly([-a,1],p)
    assert rr==[31,52,69] and root_prod==nmod_poly([2,3,-12,4],p)
    def evalU(A,t):
        # G,D,F all have no remaining v variable.
        out=[0]*(int(A.degrees()[2])+1)
        for (i,j,k),c in A.terms():
            assert j==0
            out[k]=(out[k]+int(c)*pow(t,i,p))%p
        return nmod_poly(out,p)
    def enc(t): return [int(c) for c in t]

    records=[]
    if supplied is not None:
        assert supplied["prime"]==p and len(supplied["rows"])==3
    for idx,a in enumerate(rr):
        f,g,d=[evalU(A,a) for A in (F,G,D)]
        assert f.degree()==30  # unit top coefficient in each u component
        roots=f.factor()[1]
        # Inventory is informational: the checks below use the WHOLE f.
        assert sum(int(q.degree())*m for q,m in roots)==30
        inv=[]
        if supplied is not None:
            rec=supplied["rows"][idx]
            assert rec["u"]==a and rec["f"]==enc(f)
        for key,row in zip(("rankInv","doubleInv"),(g,d)):
            if supplied is None:
                one,fside,gside=f.xgcd(row)
                assert one==nmod_poly([1],p)
                assert fside*f+gside*row==one
                gside=gside%f
            else:
                seq=rec[key]
                assert 0<len(seq)<=30 and all(type(c) is int and 0<=c<p for c in seq)
                gside=nmod_poly(seq,p)
                assert enc(gside)==seq
            assert (gside*row)%f==nmod_poly([1],p)
            inv.append(enc(gside))
        records.append({'u':a,'f':enc(f),'rankInv':inv[0],'doubleInv':inv[1]})
        print(f'u={a}: whole degree-{f.degree()} leading and two resultant units; '
              f'modular factor dimensions {[(q.degree(),m) for q,m in roots]}',flush=True)
    return {'prime':p,'rows':records}

def main():
    ap=ArgumentParser()
    ap.add_argument('research',type=Path)
    c=ap.add_mutually_exclusive_group()
    c.add_argument('--write',type=Path)
    c.add_argument('--verify',type=Path)
    a=ap.parse_args()
    t=monotonic()
    d=make(a.research,json.loads(a.verify.read_text()) if a.verify else None)
    if a.write: a.write.write_text(json.dumps(d,separators=(',',':'))+'\n')
    if a.verify: assert json.loads(a.verify.read_text())==d
    print(f'exact deflations, exceptional branches, and all six whole-quotient units; {monotonic()-t:.2f}s',flush=True)

if __name__=='__main__':
    main()
