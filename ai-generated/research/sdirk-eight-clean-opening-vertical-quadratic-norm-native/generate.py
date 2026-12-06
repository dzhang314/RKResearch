#!/usr/bin/env python3
"""Generate two small exact norm/GCD certificates from pinned old form lists.

No symbolic bivariate projection, no third-party dependencies. The first
packed identity pays the actual norm, the second gives an inverse of the
other actual norm in the entire degree-preserving F_11 quotient.
Only this isolated proposal's two new files are written with --write.
"""
import argparse,ast,hashlib,json,re,subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
REPO=None
COMMIT="2485ab5ea9f55e5a7365755b821ea9a8987ed56d"
SOURCES={
    "One":"02a32788951295ffa4f4224023d6b50348eff6bb224ded192906e69f39c31c90",
    "Two":"08203f606b41fcc44118061ea9a98f41dab803e430afd5ba573a69db6f344c3d",
}
P=11

def digest(s): return hashlib.sha256(s).hexdigest()

def tr(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a

def padd(a,b):
    return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b)))])

def scale(a,n):return tr([n*x for x in a])

def sub(a,b):return padd(a,scale(b,-1))

def mul(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return tr(c)

def mod(a):return tr([x%P for x in a])

def norm(a):return sum(map(abs,a))

def ev(a,x):
    y=0
    for c in reversed(a):y=c+x*y
    return y

def divrem(a,b):
    a,b=mod(a),mod(b)
    q=[0]*max(0,len(a)-len(b)+1)
    assert b
    inv=pow(b[-1],-1,P)
    while len(a)>=len(b):
        j=len(a)-len(b);c=(a[-1]*inv)%P;q[j]=c
        a=mod(sub(a,[0]*j+scale(b,c)))
    return tr(q),a

def bezout(a,b):
    r,s=mod(a),mod(b)
    ar,as_=[1],[]
    br,bs=[],[1]
    while s:
        q,t=divrem(r,s)
        r,s=s,t
        ar,as_=as_,mod(sub(ar,mul(q,as_)))
        br,bs=bs,mod(sub(br,mul(q,bs)))
    assert len(r)==1 and r[0]!=0
    c=pow(r[0],-1,P)
    A,M=mod(scale(ar,c)),mod(scale(br,c))
    assert mod(padd(mul(a,A),mul(b,M)))==[1]
    return A,M

def read_forms(label):
    path=f"ai-generated/lean/RKCert/ReviewedNative/SDIRK8SingularProjection{label}Data.lean"
    raw=subprocess.check_output(["git","-C",str(REPO),"show",f"{COMMIT}:{path}"])
    assert digest(raw)==SOURCES[label],(label,digest(raw))
    body=raw.decode().split("def forms")[1].split("def diagonal")[0]
    rs=[]
    for line in body.splitlines():
        if line.strip().startswith("|"):
            cells=[ast.literal_eval(t) for t in re.findall(r"\.atom (\[[^\]]*\])",line)]
            assert len(cells)==7
            rs.append(cells)
    assert len(rs)==3
    return rs

def quadratic_norm(row):
    # Mirror the exact Expr recursion; the bounds are circuit bounds, not
    # cancellation-dependent polynomial coefficient norms.
    a=b=[]
    ba=bb=0
    for f in reversed(row):
        a,b=padd(f,b),padd(a,scale(b,2))
        ba,bb=norm(f)+bb,ba+2*bb
    z=sub(padd(mul(a,a),scale(mul(a,b),2)),mul(b,b))
    cap=ba*ba+2*ba*bb+bb*bb
    assert norm(z)<=cap
    return z,cap

def certificate(label):
    f=read_forms(label)
    D,dn=quadratic_norm(f[0])
    W,wn=quadratic_norm(f[1])
    # Reduction at the atoms is exactly the represented-numerator
    # certificate's modExpr. Modulus 11 leaves scalar 2 unchanged.
    Wm,wm=quadratic_norm([mod(x) for x in f[1]])
    assert mod(Wm)==mod(W)
    Dm=mod(D)
    assert len(Dm)==len(D) and len(D)>1
    A,M=bezout(Dm,Wm)
    err=sub(padd(mul(Dm,A),mul(Wm,M)),[1])
    assert all(c%P==0 for c in err)
    J=tr([c//P for c in err])
    B0=1<<(dn+norm(D)).bit_length()
    BC=norm(Dm)*norm(A)+wm*norm(M)+1+P*norm(J)
    B=1<<BC.bit_length()
    assert dn+norm(D)<B0 and BC<B
    assert ev(Dm,B)*ev(A,B)+ev(Wm,B)*ev(M,B)==1+P*ev(J,B)
    def ls(z):return "["+",".join(map(str,z))+"]"
    src=f'''module

public import RKCert.ReviewedNative.PolynomialQuadraticNormProjection
public import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator
public import RKCert.ReviewedNative.SDIRK8SingularProjection{label}Data
import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! The two already-paid fourth-clock forms cannot both vanish
when the other opening satisfies the clean quadratic equation.
The first norm keeps its degree in characteristic eleven. -/
namespace RKResearch.Certified.Graded.VerticalSexticProjection.{label}
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open Bivariate Bivariate.QuadraticNorm

def cleanNormDiagonal : ZP := {ls(D)}
def cleanNormQuotient : ZP := {ls(A)}
def cleanNormMultiplier : ZP := {ls(M)}
def cleanNormCorrection : ZP := {ls(J)}

theorem cleanNormDiagonal_checked :
    equalCheck {B0} (normExpr (forms 0)) (.atom cleanNormDiagonal)=true := by decide

set_option maxRecDepth 2048 in
theorem cleanNormInverse_checked :
    ReducedNumerator.certified 11 cleanNormDiagonal [1] cleanNormMultiplier
      cleanNormQuotient cleanNormCorrection (normExpr (forms 1)) {B}=true := by decide

theorem clean_forms_excluded {{K : Type*}} [Field K] [CharZero K] (g v : K)
    (clean : 1+2*v-v^2=0) (r0 : Bivariate.value g v (forms 0)=0)
    (r1 : Bivariate.value g v (forms 1)=0) : False := by
  have d0 : eval cleanNormDiagonal g=0 :=
    (eq_of_packed g cleanNormDiagonal_checked).symm.trans (norm_read_zero g v clean _ r0)
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have nz := ReducedNumerator.physical_ne_zero (S:=ZMod 11) 11 cleanNormDiagonal [1]
    cleanNormMultiplier cleanNormQuotient cleanNormCorrection cleanNormDiagonal.dropLast
    ({D[-1]}) (normExpr (forms 1)) (by decide) (by decide) (by decide) (by decide)
    cleanNormInverse_checked (by simp [IntegerPolyRootReplay.eval]) g d0
  exact nz (norm_read_zero g v clean _ r1)

end RKResearch.Certified.Graded.VerticalSexticProjection.{label}
'''
    meta=dict(fibre=label,prime=P,degrees=[len(D)-1,len(W)-1],
              diagonal_top=D[-1],diagonal_top_mod=D[-1]%P,
              norm_check_radix=B0,norm_check_bound=dn+norm(D),
              inverse_radix=B,inverse_bound=BC,
              packed_norm_bits=ev(D,B0).bit_length(),
              packed_inverse_bits=max(abs(ev(Dm,B)*ev(A,B)).bit_length(),
                                      abs(ev(Wm,B)*ev(M,B)).bit_length()),
              lengths=list(map(len,[D,A,M,J])),
              forms_source_sha256=SOURCES[label],lean_sha256=digest(src.encode()))
    return src,meta

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    global REPO
    REPO=args.repo.resolve()
    data=[]
    for L in ("One","Two"):
        source,meta=certificate(L)
        leaf=f"SDIRK8CleanOpeningVertical{L}Guard.lean"
        paths=[(HERE/row.split(maxsplit=1)[1]).resolve()
            for row in (HERE/"COMPILE-ORDER").read_text().splitlines()
            if Path(row.split(maxsplit=1)[1]).name==leaf]
        assert len(paths)==1
        path=paths[0]
        if args.write:
            assert not path.exists()
            path.write_text(source)
        else:
            assert path.read_text()==source
        data.append(meta)
        print(json.dumps(meta,sort_keys=True))
    meta=json.dumps({"commit":COMMIT,"certificates":data},sort_keys=True,indent=2)+"\n"
    path=HERE/"NORM-GCD-CERTIFICATES.json"
    if args.write:
        assert not path.exists()
        path.write_text(meta)
    else:
        assert path.read_text()==meta

if __name__=="__main__":main()
