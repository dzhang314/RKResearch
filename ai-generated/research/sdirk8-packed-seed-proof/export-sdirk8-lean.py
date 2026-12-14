#!/usr/bin/env python3
"""Export or separately audit the compact SDIRK8 normalized Lean tableau data.

Use with SymPy/python-flint and a repository containing SOURCE_COMMIT:
  python export-sdirk8-lean.py --repo RKResearch > SDIRK8ACWordWitnessData.lean
  python export-sdirk8-lean.py --repo RKResearch --audit SDIRK8ACWordWitnessData.lean
Never use Python -O. No network and no non-stdout writes.
"""
import argparse
from hashlib import sha256
import ast
import contextlib
import io
from math import lcm
from pathlib import Path
import re
import subprocess

from flint import fmpq as Q, fmpq_poly as P

COMMIT = "73c59481404c6be757f8c90e2f49fc6bfdd852ec"
SOURCE = "ai-generated/research/sdirk8-linear-order-witness/verify.py"
SOURCE_SHA = "4e6d91dac21871de4a9c3a9e86565405c867a6ea689db97473174b4fcd9d4e51"
NAMES = ("aSeed", "mSeed", "lambdaSeed", "xiSeed", "groupInverse")
O, I = P([]), P([1])

def canonical(repo):
    raw = subprocess.check_output(["git", "-C", str(repo), "show", f"{COMMIT}:{SOURCE}"])
    assert sha256(raw).hexdigest() == SOURCE_SHA
    reference = {"__name__": "__main__", "__file__": SOURCE}
    report = io.StringIO()
    with contextlib.redirect_stdout(report):
        exec(compile(raw, SOURCE, "exec"), reference)
    assert "all 255 exact binary word evaluations" in report.getvalue()
    assert "actual order-five fork residual" in report.getvalue()
    return reference

def to_y(f):
    """z-representative f(z) to y-representative f(y/13)."""
    return P([c / 13**j for j, c in enumerate(f)])

def to_z(f):
    return P([c * 13**j for j, c in enumerate(f)])

def util(mod):
    def mul(a, b):
        return a*b % mod
    def prod(xs):
        p = I
        for q in xs:
            p = mul(p, q)
        return p
    def read(coeffs, x):
        p = O
        for q in reversed(coeffs):
            p = mul(p, x)+q
        return p
    return mul, prod, read

def lift_reference(d):
    f = to_y(d["w"])
    mod = f / f[f.degree()]
    assert mod.degree() == 28 and all(c.denominator == 1 for c in mod)
    seeds = tuple(to_y(d[n]) for n in ("AA", "MM", "lstar", "xi"))
    return mod, seeds

def export_inverse(d, mod):
    """Independent source factors, expressed using the canonical generator's output."""
    qmul, prod, _ = util(mod)
    ell = Q(17, 6)*d["AA"]-9
    w_a = d["ev"](d["H"].subs(d["X"], d["a"]))/5
    delt = -d["ev"](d["F"].subs(d["X"], d["a"]))-d["mul"](ell,w_a)
    ff = list(map(to_y, d["Diff"][:5]+d["lv"][:5]+[ell, delt]))
    comb = prod(ff)
    gcd, inv, cofactor = comb.xgcd(mod)
    assert gcd == I and comb*inv+mod*cofactor == I and qmul(comb, inv) == I
    return inv

def packet_syntax(mod, seeds):
    hdr = f"""module

public import RKCert.ReviewedNative.RationalListResidue

@[expose] public section

/-! Compact degree-28 data for the ten-stage strict SDIRK affine-word witness.
Only four construction seeds and one grouped inverse are stored. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open IntegerPolyRootReplay (ZP)
open IntegerPolyRootReplay.RationalResidue

-- Data exported from {COMMIT}.
-- {SOURCE}
-- Canonical source SHA-256: {SOURCE_SHA}.
-- y = 13 z, coefficients in ascending powers of y; P is monic.
"""
    def ilist(cs):
        # Single numeral formatting makes large integer lists easy to parse/audit.
        return "[\n  "+",\n  ".join(map(str, cs))+"\n]"
    result = hdr+"def P : ZP := "+ilist(map(int, mod))+"\n"
    for name, poly in zip(NAMES, seeds):
        assert poly.degree() < 28
        den = lcm(*(int(c.denominator) for c in poly))
        nums = [(c*den).numerator for c in poly]
        assert all((c*den).denominator == 1 for c in poly)
        result += f"\ndef {name} : QP := fractions\n  {den} "+ilist(nums)+"\n"
    return (result+"\nend RKResearch.Certified.SDIRK8ACWordWitness\n").encode()

def parse_packet(raw):
    t = raw.decode()
    mod = re.search(r"^def P : ZP := (\[.*?\])", t, re.MULTILINE|re.DOTALL)
    assert mod
    mod = P(ast.literal_eval(mod.group(1)))
    assert mod.degree() == 28 and mod[28] == 1
    seeds = []
    for name in NAMES:
        data = re.search(r"^def "+name+r" : QP := fractions\s+(\d+) (\[.*?\])",t,re.MULTILINE|re.DOTALL)
        assert data
        den = int(data.group(1))
        nums = ast.literal_eval(data.group(2))
        assert den>0 and len(nums)==28 and isinstance(nums,list)
        seeds.append(P([Q(n,den) for n in nums]))
    return mod, seeds

def rebuild(mod, seeds):
    """Independent compact constructor; no original root selection or matrix inversion used."""
    a, m, lam, xi, inv = seeds
    z = P([0,Q(1,13)])
    x = list(map(P,[[1],[4],[7]]))+[a,m,z-m,z-a,z-7,z-4,z-1]
    mul, prod, read = util(mod)
    def dot(row, col):
        return sum((mul(r,c) for r,c in zip(row,col,strict=True)),O)
    def trans(M):
        return list(map(list,zip(*M,strict=True)))
    def mm(A,B):
        return [[dot(r,c) for c in trans(B)] for r in A]
    zpow=[I]
    for _ in range(9):
        zpow.append(mul(zpow[-1],z))
    def nodal(indices):
        p=[I]
        for j in indices:
            p=[-mul(x[j],p[0])]+[r-mul(x[j],s) for r,s in zip(p,p[1:])]+[p[-1]]
        return p
    h=[P([Q(18,5)]),P([Q(-3)]),P([Q(2,5)])]
    f=[P([-18]),P([33]),P([Q(-19,2)]),P([Q(2,3)])]
    ell=Q(17,6)*a-9
    delta_num=-read(f,a)-mul(ell,read(h,a))
    phat=[nodal(j for j in range(10) if j!=i) for i in range(5)]
    D=[read(n,x[i]) for i,n in enumerate(phat)]
    L=[sum((mul(c,zpow[j])/(j+1) for j,c in enumerate(n)),O)
        +mul(x[i]-z/2,lam) for i,n in enumerate(phat)]
    factors=D+L+[ell,delta_num]
    assert mul(prod(factors),inv)==I
    # Independent reciprocal-product check, no xgcd/generic matrix inversion.
    rec=[mul(inv,prod(factors[:i]+factors[i+1:])) for i in range(len(factors))]
    assert all(mul(u,v)==I for u,v in zip(factors,rec))
    di,li,e_inv,dn_inv=rec[:5],rec[5:10],rec[10],rec[11]
    dl_inv=mul(ell,dn_inv)
    b_head=[mul(u,v) for u,v in zip(L,di)]
    b=b_head+b_head[::-1]
    bi_head=[mul(u,v) for u,v in zip(D,li)]
    bi=bi_head+bi_head[::-1]
    wc=[[P([Q(t,d)]) for t in n] for n,d in
        [([28,-11,1],18),([-7,8,-1],9),([4,-5,1],18)]]
    head=[I,P([-2]),P([Q(11,5)]),-mul(read(f,a),e_inv)]
    s=lambda v:sum((mul(mul(head[k],L[k]),read(wc[k],v)) for k in range(3)),O)
    du_inv=mul(di[3],prod(a-x[j] for j in range(4,10)))
    corr=mul(mul(head[3],L[3])-s(a),du_inv)
    def gi(i):
        if i<4:return head[i]
        p=s(x[i])+mul(corr,prod(x[i]-x[j] for j in range(3)))
        return mul(p,li[i] if i<5 else -li[9-i])
    g=[gi(i) for i in range(10)]
    T=[[I,t,mul(t,t),v] for t,v in zip(x,g)]
    R=[]
    for _,t,k,v in T:
        al=(3-t)/2
        R.append([t-1,(k+v)/2-t,(mul(t,k)+mul(t+al,v))/3-k,mul(al-1,v)])
    card_a=[read(c,a) for c in wc]
    def decode(r):
        v=mul(r[3]-dot(h,r[:3]),dl_inv)
        return [dot(c,r[:3])-mul(v,k) for c,k in zip(wc,card_a)]+[v]
    n=[[O]*5, [P([3]),O,O,O,O], [P([Q(9,5)]),P([Q(21,5)]),O,O,O],
       [dot(c,R[3][:3]) for c in wc]+[O,O],decode(R[4])+[O]]
    assert mm(n,T[:5])==R[:5]
    cross=[[mul(b[4-j],n[4-j][i]) for j in range(5)] for i in range(5)]
    gap=[[mul(b[9-i],R[9-i][k])-cross_entry for k,cross_entry in enumerate(cross_r)]
         for i,cross_r in enumerate(mm(cross,T[5:]))]
    U=[row+[I if i==4 else O] for i,row in enumerate(T[:5])]
    Uinv=[decode([I if i==k else O for k in range(4)])+[O] for i in range(4)]
    Uinv.append([-v for v in decode(T[4])]+[I])
    eye=[[I if i==j else O for j in range(5)] for i in range(5)]
    assert mm(U,Uinv)==mm(Uinv,U)==eye
    K=mm(trans(U),gap)
    Qs=[k+[K[4][i] if i<4 else xi] for i,k in enumerate(K)]
    mid=mm(trans(Uinv),mm(Qs,Uinv))
    assert trans(mid)==mid and mm(mid,T[:5])==gap
    B=[]
    for i in range(10):
        row=[]
        for j in range(10):
            if i<=j:r=I if i==j else O
            elif i<5:r=n[i][j]
            elif j<5:r=mul(bi[i],mid[9-i][j])
            else:r=mul(bi[i],cross[9-i][j-5])
            row.append(r)
        B.append(row)
    assert [sum(row,O) for row in B]==x
    return B,b,factors

def audit(raw, d):
    mod, seeds = parse_packet(raw)
    pin, exact = lift_reference(d)
    assert mod==pin and tuple(seeds[:4])==exact
    B,b,factors=rebuild(mod,seeds)
    assert list(map(to_z,factors[:5]))==d["Diff"][:5]
    assert list(map(to_z,factors[5:10]))==d["lv"][:5]
    assert [[to_z(q) for q in row] for row in B]==d["Bfinal"]
    assert list(map(to_z,b))==d["b"]
    print("PASS: degree 28, all four seed residues and 12 realized reciprocal products")
    print("PASS: 100/100 normalized B entries, 10/10 b entries, and 10/10 row sums")
    print("artifact",len(raw),"bytes SHA256",sha256(raw).hexdigest())
    for n,f in zip(NAMES,seeds):
        dn=lcm(*(int(c.denominator) for c in f))
        rawnums=[int((c*dn).numerator) for c in f]
        print(n,"degree",f.degree(),"common denominator bits",dn.bit_length(),
              "maximum numerator bits",max(abs(n).bit_length() for n in rawnums),
              "decimal data bytes",len(str(dn))+sum(map(lambda x:len(str(x)),rawnums)))

def main():
    import sys
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",type=Path,default=Path("."))
    ap.add_argument("--audit",type=Path)
    ap.add_argument("--selftest",action="store_true",
                    help="construct and separately parse/compare without writing files")
    args=ap.parse_args()
    d=canonical(args.repo)
    if args.audit:
        audit(args.audit.read_bytes(),d)
        return
    mod,seeds=lift_reference(d)
    raw=packet_syntax(mod,seeds+(export_inverse(d,mod),))
    if args.selftest:
        audit(raw,d)
    else:
        sys.stdout.buffer.write(raw)

if __name__=="__main__":
    main()
