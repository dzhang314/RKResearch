#!/usr/bin/env python3
"""Generate exact monic-quartic packet for the nonzero-slope dormant cubic."""
import argparse
from pathlib import Path
import math
import sympy as s

ap = argparse.ArgumentParser()
ap.add_argument("--out", default=".")
ap.add_argument("--check", action="store_true")
ap.add_argument("--extended", action="store_true")
ap.add_argument("--data-only", action="store_true")
cmd = ap.parse_args()
X,x,y,v,u=s.symbols("X x y v u")
Q=s.Rational
P2=X**2-Q(6,5)*x*X+Q(3,10)*x**2
P3=X**3+(u-Q(12,7)*x)*X**2+(Q(6,7)*x**2-Q(6,5)*x*u)*X-Q(4,35)*x**3+Q(3,10)*x**2*u
lam=14*(5*(y+1)-6*x)
nu=-60*x**2+120*x*(y+1)-21*(3*y**2+4*y+3)
F=5*y**4+(20-24*x)*y**3+(47*x**2-96*x+50)*y**2+(-40*x**3+116*x**2-96*x+20)*y+12*x**4-40*x**3+47*x**2-24*x+5
Fv=s.expand(125*F.subs(y,v/5))
assert s.Poly(Fv,v).LC()==1
E=4*x**2-30*x+25
raw=s.Poly(X*(X-x)*(X-y)*P3,X)
C0=[];C1=[]
for k in range(6):
    m=s.expand(sum(b/Q(k+a+1) for (a,),b in raw.terms()))
    assert s.degree(m,u)<=1
    C0.append(m.subs(u,0))
    C1.append(s.diff(m,u))
Mq=[s.Poly((lam*a+nu*b).subs(y,v/5).expand(),v,x,domain=s.QQ)
    for a,b in zip(C0,C1)]
D=math.lcm(*(int(c.q) for a in Mq for c in a.coeffs()))
assert D==4950000
M=[s.Poly(m.as_expr()*D,v,x,domain=s.ZZ).as_expr() for m in Mq]

ns="RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic"
opens="""open RKResearch.Certified.Arithmetic.IntegerTape
open RKResearch.Certified.Arithmetic.Quartic
open scoped Matrix
"""
end=f"\nend {ns}\n"
def put(name,text):
    p=Path(cmd.out)/name
    if cmd.check:
        assert p.read_text()==text,p
    else:
        p.write_text(text)
def tape(f):
    p=s.Poly(f,x,domain=s.ZZ)
    if p.is_zero:
        return "[]"
    return "["+",".join(str(p.nth(i)) for i in range(p.degree()+1))+"]"
def vec4(poly):
    p=s.Poly(poly,v)
    return "!["+",\n  ".join(tape(p.nth(i)) for i in range(4))+"]"
def rewrite_own_vec(name,poly):
    q=s.Poly(poly,v)
    return ''.join(f"  have p{j} : {name} {j}={tape(q.nth(j))} := rfl"+chr(10)
                   for j in range(4))
def rc(q):
    q=Q(q)
    return f"({q.p}:K)" if q.q==1 else f"({q.p}/{q.q}:K)"
def expr(poly,variables=(x,y)):
    pp=s.Poly(poly,*variables,domain=s.QQ)
    return "(" + ("+".join(rc(c)+"".join(f"*{z}^{d}" if d>1 else f"*{z}" if d else ""
                  for z,d in zip(variables,dg)) for dg,c in pp.terms() if c) or "0:K") + ")"
def header(imports,desc):
    return ("module\n\n" + "\n".join("public import "+n for n in imports) +
            "\nimport Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.NormNum\n"
            "import Mathlib.Tactic.Ring\nimport Mathlib.Tactic.LinearCombination\nimport Mathlib.Tactic.FinCases\n\n"
            f"@[expose] public section\n\n/-! # {desc} -/\nnamespace {ns}\n{opens}\n")
def audit(mod,names):
    put("Audit"+mod+".lean","module\nimport "+mod+"\n"+
        "".join(f"#check {ns}.{nm}\n#print axioms {ns}.{nm}\n" for nm in names))

txt=header(["RKMonicQuarticArithmetic"],"Integral quartic and six homogenized cubic moment lists")
txt+=f"def monicTape : V Tape := {vec4(Fv-v**4)}\n\ndef exceptionallyZeroX : Tape := {tape(E)}\n\n"
for i,p in enumerate(M):
    txt+=f"def momentTape{i} : V Tape := {vec4(p)}\n\n"
txt += "def allMomentTapes : Fin 6→V Tape := !["+",".join(f"momentTape{i}" for i in range(6))+"]\n\n"
gs=[]
for j in (2,3):
    rawDet=s.Matrix([[M[i+k] for k in range(3)] for i in (0,1,j)]).det(method="domain-ge")
    g=s.Poly(s.rem(rawDet,Fv,v),x,v,domain=s.ZZ).as_expr()
    gs.append(g)
    assert s.degree(g,v)==3 and s.degree(g,x)==18
    txt+=f"""def gComputed{j} : V Tape :=
  det3 (quotientOps tapeOps monicTape)
    ![momentTape0,momentTape1,momentTape2]
    ![momentTape1,momentTape2,momentTape3]
    ![momentTape{j},momentTape{j+1},momentTape{j+2}]

def gExact{j} : V Tape := {vec4(g)}

"""
put("RKNoUnitCubicMomentTapeData.lean",txt+end)
if cmd.data_only:
    raise SystemExit(0)

for part in (0,1):
    txt=header(["RKNoUnitCubicMomentTapeData","RKTwoEndedBackwardProjection","RKTwoEndedHankelMoments"],
               "Exact interpretation of the cleared cubic moments")
    txt+="\nnoncomputable section\nvariable {K : Type*} [Field K] [CharZero K]\n\n"
    names=[]
    if part==0:
        names.append("monic_tape_value")
        txt+=f"""theorem monic_tape_value (x y : K) :
    monicValue (5*y) (evaluate x ∘ monicTape)=125*twoEndedBackQuartic x y := by
{rewrite_own_vec('monicTape',Fv-v**4)}  simp only
    [monicValue,value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedBackQuartic] <;> ring

"""
    for i in range(part*3,part*3+3):
        nm=f"moment_tape_value_{i}"
        names.append(nm)
        txt+=f"""theorem {nm} {{x y u : K}}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape{i})=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y {i} := by
  rw [two_ended_cubic_hankel_moment]
{rewrite_own_vec(f'momentTape{i}',M[i])}  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination {expr(-D*C1[i])}*fit

"""
    name=f"RKNoUnitCubicMomentTapeSemantics{part}"
    put(name+".lean",txt+''.join(f"#print axioms {nm}\n" for nm in names)+"\nend\n"+end)
    audit(name,names)

for j in (2,3):
    txt=header(["RKNoUnitCubicMomentTapeData"],"Exact four-coefficient quotient reduction")
    txt+=f"""theorem g_exact_{j} : (fun i=>trim (gComputed{j} i))=gExact{j} := by
  funext i
  fin_cases i <;> decide

#print axioms g_exact_{j}
"""
    name=f"RKNoUnitCubicMomentTapeReduce{j}"
    put(name+".lean",txt+end)
    audit(name,[f"g_exact_{j}"])

# The exceptional abscissae need only this small rational identity modulo E.
redF=s.rem(Fv,E,x).expand()
redG=s.rem(gs[0],E,x).expand()
alpha=(15+5*s.sqrt(5))/4
def fq(p):
    return s.Poly(p.subs(x,alpha),v,extension=s.sqrt(5))
U,VV,d=s.gcdex(fq(redF),fq(redG))
assert s.expand(d.as_expr()-(v+5-6*alpha))==0
def transport(p):
    return s.Poly(p.as_expr().subs(s.sqrt(5),(4*x-15)/5).expand(),x,v,domain=s.QQ).as_expr()
a,b=transport(U),transport(VV)
hf=s.exquo(Fv-redF,E,x)
hg=s.exquo(gs[0]-redG,E,x)
ht=s.exquo(s.expand(a*redF+b*redG-(v+5-6*x)),E,x)
txt=header(["RKNoUnitCubicMomentTapeData"],"The exact exceptional abscissa forces zero slope")
txt+=f"""\nnoncomputable section
variable {{K : Type*}} [Field K] [CharZero K]

private theorem special_quartic_read (x v : K) (e : 4*x^2-30*x+25=0) :
    monicValue v (evaluate x ∘ monicTape)={expr(redF,(x,v))} := by
{rewrite_own_vec('monicTape',Fv-v**4)}  simp only
    [monicValue,value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num
  linear_combination {expr(hf,(x,v))}*e

private theorem special_cubic_read (x v : K) (e : 4*x^2-30*x+25=0) :
    value v (evaluate x ∘ gExact2)={expr(redG,(x,v))} := by
{rewrite_own_vec('gExact2',gs[0])}  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num
  linear_combination {expr(hg,(x,v))}*e

theorem exceptional_x_common_root_has_zero_slope {{x v : K}}
    (exception : evaluate x exceptionallyZeroX=0)
    (f : monicValue v (evaluate x ∘ monicTape)=0)
    (g : value v (evaluate x ∘ gExact2)=0) :
    v+5-6*x=0 := by
  have e : 4*x^2-30*x+25=0 := by
    simp only [exceptionallyZeroX,evaluate_cons,evaluate_nil] at exception
    norm_num at exception
    linear_combination exception
  rw [special_quartic_read x v e] at f
  rw [special_cubic_read x v e] at g
  linear_combination {expr(a,(x,v))}*f+{expr(b,(x,v))}*g-{expr(ht,(x,v))}*e

#print axioms exceptional_x_common_root_has_zero_slope

end
"""
name="RKNoUnitCubicSpecialX"
put(name+".lean",txt+end)
audit(name,["exceptional_x_common_root_has_zero_slope"])

if cmd.extended:
    qs=[]
    for j,g in zip((2,3),gs):
       R=s.Poly(s.resultant(Fv,g,v),x,domain=s.ZZ)
       c,d=R.primitive()
       B=d.exquo(s.Poly(E**3,x,domain=s.ZZ))
       assert (B*s.Poly(E**3,x,domain=s.ZZ))*c==R and B.degree()==66
       qs.append(B)
       txt=header(["RKNoUnitCubicMomentTapeData"],"Exact univariate deflation of the monic quartic norm")
       txt+=f"""def deflatedNorm{j} : Tape := {tape(B.as_expr())}
def normContent{j} : ℤ := {c}

/-- The norm reduces to one integer multiple of the cube
of the exceptional abscissa polynomial times the deflation. -/
theorem norm_tape_deflated_{j} :
    trim (quarticNorm tapeOps monicTape gExact{j})=
      trim (scale normContent{j}
        (IntegerTape.mul (IntegerTape.mul exceptionallyZeroX (IntegerTape.mul exceptionallyZeroX exceptionallyZeroX))
                         deflatedNorm{j})) := by decide

#print axioms norm_tape_deflated_{j}
"""
       name=f"RKNoUnitCubicNorm{j}"
       put(name+".lean",txt+end)
       audit(name,[f"norm_tape_deflated_{j}"])

    def gcdex_int(P,Q2):
        b0=(P,s.Poly(1,x,domain=s.ZZ),s.Poly(0,x,domain=s.ZZ),1)
        b1=(Q2,s.Poly(0,x,domain=s.ZZ),s.Poly(1,x,domain=s.ZZ),1)
        while True:
            f,uf,vf,cf=b0
            g,ug,vg,cg=b1
            if g.degree()==0:
                k=cg*int(g.LC())
                assert k and ug*P+vg*Q2==k
                return ug,vg,k
            d,r=s.pdiv(f,g)
            power=int(g.LC())**(f.degree()-g.degree()+1)
            assert power*f==d*g+r and not r.is_zero
            c,r=r.primitive()
            lcd=math.lcm(cf,cg)
            U=(lcd//cf)*power*uf-(lcd//cg)*d*ug
            V=(lcd//cf)*power*vf-(lcd//cg)*d*vg
            z=lcd*int(c)
            g0=math.gcd(z,*(int(t) for t in U.coeffs()+V.coeffs()))
            b0,b1=b1,(r,U.exquo_ground(g0),V.exquo_ground(g0),z//g0)
    B,C,N=gcdex_int(*qs)
    txt=header(["RKNoUnitCubicNorm2","RKNoUnitCubicNorm3"],"Integer Bézout certificate for the two degree-66 deflations")
    txt+=f"""def deflatedBezoutLeft : Tape := {tape(B.as_expr())}
def deflatedBezoutRight : Tape := {tape(C.as_expr())}
def deflatedBezoutConstant : ℤ := {N}

theorem deflated_bezout_tape :
    trim (IntegerTape.add (IntegerTape.mul deflatedBezoutLeft deflatedNorm2)
      (IntegerTape.mul deflatedBezoutRight deflatedNorm3))=[deflatedBezoutConstant] := by decide

theorem deflated_bezout_constant_ne_zero : deflatedBezoutConstant≠0 := by decide

#print axioms deflated_bezout_tape
#print axioms deflated_bezout_constant_ne_zero
"""
    name="RKNoUnitCubicNormBezout"
    put(name+".lean",txt+end)
    audit(name,["deflated_bezout_tape","deflated_bezout_constant_ne_zero"])

print("Cleared moments:",D,"terms",[len(s.Poly(f,x,v).terms()) for f in M],
      "reduced projections:",[len(s.Poly(g,x,v).terms()) for g in gs])
