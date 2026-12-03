"""Generate two explicit degree-four-in-V ideal combinations in each vertical phase."""
from functools import reduce
from pathlib import Path
from itertools import combinations
from flint import fmpz_poly as Z, fmpq_poly as Rat
from hashlib import sha256
import json,sys,os
R=Path(os.environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
H=R/"sdirk-eight-nine-chain-single-vertical-unique-parameters"/"minors.json"
D=R/"sdirk-eight-depth-nine-no-vertical-ends"/"controls.json"
assert sha256(H.read_bytes()).hexdigest()=="338f4802109382a26fba7493131be6edabbea21311dd87d96c43a56e018143cc"
assert sha256(D.read_bytes()).hexdigest()=="3d451c1ea3e0c156b0bd76afa383e65923b0d1c2ac1aec658c42ebb747f8f037"
X=Z([0,1])
def det(M):
    a=[list(row)for row in M];n=len(a);p=Z([1]);s=1
    for k in range(n-1):
        c=next((j for j in range(k,n)if a[j][k]),None)
        if c is None:return Z([])
        if k!=c:a[k],a[c]=a[c],a[k];s=-s
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j],r=divmod(a[k][k]*a[i][j]-a[i][k]*a[k][j],p);assert not r
        p=a[k][k]
    return s*a[-1][-1]
def l1(f):return sum(abs(int(z))for z in f)
def leanlist(x):return "["+",".join(str(int(z))for z in x)+"]"
def bound(n):return 2**(n.bit_length())
def reprint(path,s):
    if "--emit" in sys.argv:path.write_text(s)
    else:assert path.read_text()==s,path
def section(headers,ns):
    return "module\n\n"+"\n".join("public import "+h for h in headers)+"\n\n@[expose] public section\nnamespace "+ns+"\nopen RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate\n\n"
def phase(rec):
    u=rec["x"];suffix=["One","Two"][u-1];N="SDIRK8SingularProjection"+suffix
    ns="RKResearch.Certified.Graded.VerticalSexticProjection."+suffix
    loc=Path(os.environ.get("RK_LEAN_DEST",Path(__file__).resolve().parents[2]/"lean"/"RKCert"/"ReviewedNative"))
    d=Z(next(s["field"]for s in json.loads(D.read_text())if s["kind"]=="single"and s["u"]==u))
    rows=[[Z(z)for z in r]for r in rec["sextics"]]
    A=[[Z([])]*i+r+[Z([])]*(4-i)for r in rows for i in range(5)]
    sets=[[0,1,2,3,4,5,7,8,10,13,14],[0,2,3,4,5,9,10,11,12,13,14]]
    witnesses=[]; raw=[section(["RKCert.ReviewedNative.PolynomialBivariateProjection"],ns),
        "def forms : Fin 3 → Outer\n"]
    for j,r in enumerate(rows):raw.append("  | "+str(j)+" => ["+",".join(".atom "+leanlist(t)for t in r)+"]\n")
    raw.append("\ndef diagonal : ZP := "+leanlist(d)+"\n")
    for index,I in enumerate(sets):
        T=[A[i]for i in I];sigma=det(T)
        C=[(-1)**i*det([row[1:]for k,row in enumerate(T)if k!=i])for i in range(11)]
        G=reduce(lambda a,b:a.gcd(b),[sigma,*C]);C=[y//G for y in C];sigma=sigma//G
        assert all(sum(c*a[j]for c,a in zip(C,T))==(sigma if j==0 else 0) for j in range(11))
        e=next(j for j,b in enumerate(sigma)if b);f,r=divmod(sigma,X**e*d);assert not r
        c=int(f.content())*(1 if f.leading_coefficient()>0 else -1);f=f//c
        raw.append(f"\ndef cofactor{index} : ZP := "+leanlist(f)+"\n")
        # Upper bound for each coefficient expression and its target (count 1 + zero additions).
        lim=max(sum(l1(z)*l1(row[j])for z,row in zip(C,T))+(abs(c)*l1(d)*l1(f)if not j else 0)for j in range(11))
        witnesses.append((f,c,C,e,bound(lim)))
    raw.append("\nend "+ns+"\n")
    reprint(loc/(N+"Data.lean"),"".join(raw))
    for i,((f,c,ks,e,B),I)in enumerate(zip(witnesses,sets)):
        z=[section(["RKCert.ReviewedNative."+N+"Data"],ns)]
        for j,k in enumerate(ks):z.append(f"def w{i}_{j} : ZP := "+leanlist(k)+"\n")
        z.append(f"\ndef multipliers{i} : List (Multiple (Fin 3)) :=\n  ["+",\n   ".join(f"⟨w{i}_{j}, {row%5}, {row//5}⟩"for j,row in enumerate(I))+"]\n")
        z.append(f"\ndef target{i} : Expr := .coeff ({c}) (.times (.atom (shift diagonal {e})) (.atom cofactor{i}))\n")
        z.append(f"\nset_option maxRecDepth 16384 in\nset_option maxHeartbeats 3000000 in\ntheorem certificate{i} : equalsConstant {B} (combine forms multipliers{i}) target{i} = true := by decide\n\n")
        z.append(f"theorem projected{i} "+"{K : Type*} [CommRing K] (g v : K)\n    (common : ∀ j, value g v (forms j) = 0) : read g target"+str(i)+" = 0 :=\n  projected_zero g v forms multipliers"+str(i)+" common target"+str(i)+" certificate"+str(i)+"\n\nend "+ns+"\n")
        reprint(loc/(N+"Row"+str(i)+".lean"),"".join(z))
    f0,f1=(t[0]for t in witnesses)
    E,U,V=Rat(f0).xgcd(Rat(f1));assert E==1
    import math
    L=math.lcm(int(U.denom()),int(V.denom()));U=(U*L).numer();V=(V*L).numer()
    assert U*f0+V*f1==Z([L])
    B=bound(l1(U)*l1(f0)+l1(V)*l1(f1)+abs(L))
    z=[section(["RKCert.ReviewedNative."+N+"Row0","RKCert.ReviewedNative."+N+"Row1","Mathlib.Algebra.Field.Defs"],ns)]
    z.append("def left : ZP := "+leanlist(U)+"\ndef right : ZP := "+leanlist(V)+"\n")
    z.append("def coprimeExpr : Expr := .plus (.times (.atom left) (.atom cofactor0)) (.times (.atom right) (.atom cofactor1))\n")
    z.append(f"def coprimeInteger : ℤ := {L}\n\nset_option maxRecDepth 16384 in\nset_option maxHeartbeats 3000000 in\ntheorem cofactorCertificate : equalCheck {B} coprimeExpr (.atom [coprimeInteger]) = true := by decide\n\n")
    z.append("theorem diagonal_at_common_root {K : Type*} [Field K] [CharZero K] (g v : K) (nonzero : g ≠ 0)\n    (common : ∀ j, value g v (forms j) = 0) : eval diagonal g = 0 := by\n  by_contra nz\n")
    for i,(_,l,C,e,_)in enumerate(witnesses):
        z.append(f"  have z{i} := projected{i} g v common\n  change (({l} : ℤ) : K) * (eval (shift diagonal {e}) g * eval cofactor{i} g) = 0 at z{i}\n  rw [eval_shift] at z{i}\n  have c{i} : eval cofactor{i} g = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp z{i}).resolve_left (by norm_num))).resolve_left (mul_ne_zero (pow_ne_zero _ nonzero) nz)\n")
    z.append("  have E := eq_of_packed g cofactorCertificate\n  change eval left g * eval cofactor0 g + eval right g * eval cofactor1 g = eval [coprimeInteger] g at E\n  rw [c0,c1,mul_zero,mul_zero,add_zero] at E\n  have nzL : (coprimeInteger : K) ≠ 0 := Int.cast_ne_zero.mpr (by decide)\n  apply nzL\n  simpa only [eval,mul_zero,add_zero] using E.symm\n\nend "+ns+"\n")
    txt="".join(z).replace("public import Mathlib.Algebra.Field.Defs\n","public import Mathlib.Algebra.Field.Defs\nimport Mathlib.Tactic.NormNum\n")
    reprint(loc/(N+"Exit.lean"),txt)
    print("phase",u,"integer multipliers for two 11-row pencils, V-degree 4, origin factors",tuple(t[3]for t in witnesses),"remaining degrees",tuple(q[0].degree()for q in witnesses),"cofactor Bezout constant digits",len(str(L)))
if __name__=="__main__":
    for h in json.loads(H.read_text()):phase(h)
