"""Generate six kernel-checked real signs of the literal Jacobi pencil."""
from pathlib import Path
from fractions import Fraction as F

here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-real-contact-signs'/'generate.py'
scope={'__file__':str(base)}
s=base.read_text()
exec(s[:s.index('num0,num1=')],scope)
I,T,b,cst=scope['I'],type(scope['outputs']['contact']),scope['b'],scope['z']
ops=scope['ops']
z=T.node(('geometry_z',)); u=T.node(('geometry_u',)); ids={z.i:'z',u.i:'u'}
def poly(f,v):
    acc=T.cast(0)
    for coeff in reversed(f):acc=acc*v+coeff
    return acc
J4=[1,-14,56,-84,42]
J5=[-1,20,-120,300,-330,132]
a=poly(J4,z)*poly(J5,z*u)-poly(J5,z)*poly(J4,z*u)
nodes=set()
def walk(j):
    if j in ids or j in nodes:return
    nodes.add(j)
    op,*ps=ops[j-4]
    if op!='c':
        for i in ps:walk(i)
walk(a.i)
nodes=sorted(nodes)
cases=[
    ('J','0.12577511967425788542703480235'),
    ('K','1.55925327869703989221979176570'),
    ('L','2.00639778027455006991894856368')]
Z=scope['Z']
def box(c):
    v=F(c);d=F('3e-23')
    return I(v-d,v+d)

lines=["""module

public import RKCert.ReviewedNative.DIRK11RealProjectedTuple
public import RKCert.ReviewedNative.DIRK11RealPrefixSources

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.OrdinaryBounds

open Polynomial
open scoped Polynomial
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

private theorem j4_eval (u : ℝ) :
    (Jacobi.J4 : ℝ[X]).eval u=1-14*u+56*u^2-84*u^3+42*u^4 := by
  simp [Jacobi.J4,Jacobi.coeff4,Fin.sum_univ_succ]
  ring

private theorem j5_eval (u : ℝ) :
    (Jacobi.J5 : ℝ[X]).eval u= -1+20*u-120*u^2+300*u^3-330*u^4+132*u^5 := by
  simp [Jacobi.J5,Jacobi.coeff5,Fin.sum_univ_succ]
  ring
"""]
for name,v in cases: lines.append(f'def {name}Box : Box := {b(box(v))}')
for j,v in ids.items():lines.append(f'private def a{j} (z u : ℝ) := {v}')
for j in nodes:
    op,*p=ops[j-4]; args='(z u : ℝ)'
    if op=='c':
        n,d=p[0].as_integer_ratio();f=f'(({n}:ℤ):ℝ)/(({d}:ℤ):ℝ)';args='(_ _ : ℝ)'
    elif op=='add':f=f'a{p[0]} z u+a{p[1]} z u'
    elif op=='mul':f=f'a{p[0]} z u*a{p[1]} z u'
    elif op=='neg':f=f'-(a{p[0]} z u)'
    else:raise ValueError(op)
    lines.append(f'private noncomputable def a{j} {args} : ℝ := {f}')
lines.append(f'''private theorem eval_poly (z u : ℝ) :
    (Jacobi.pencil z).eval (z*u)=a{a.i} z u := by
  simp only [Jacobi.pencil,eval_sub,eval_mul,eval_C,j4_eval,j5_eval,{','.join('a'+str(i) for i in nodes+list(ids))}]
  norm_num <;> ring''')
for name,v in cases:
    B=box(v)
    for mode,which in [('Low',0),('High',1)]:
        vals={z.i:Z,u.i:B.point(which)}
        for j in nodes:
            op,*p=ops[j-4]
            if op=='c':v=I(p[0])
            elif op=='add':v=vals[p[0]]+vals[p[1]]
            elif op=='mul':v=vals[p[0]]*vals[p[1]]
            elif op=='neg':v=-vals[p[0]]
            else:raise ValueError(op)
            vals[j]=v
        sign=vals[a.i].sign()
        assert sign
        print(name,mode,'gates',len(nodes), 'sign',sign)
        lines.append(f'namespace {name}{mode}')
        for j,v in vals.items():lines.append(f'private def b{j} : Box := {b(v)}')
        def proof(j):return f'c{j} (z:=z) (u:=u)'+(' hz hu' if j in ids or ops[j-4][0]!='c' else '')
        lines.append(f'private theorem c{z.i} {{z u : ℝ}} (hz : b{z.i}.covers z) (_ : b{u.i}.covers u) : b{z.i}.covers (a{z.i} z u) := hz')
        lines.append(f'private theorem c{u.i} {{z u : ℝ}} (_ : b{z.i}.covers z) (hu : b{u.i}.covers u) : b{u.i}.covers (a{u.i} z u) := hu')
        for j in nodes:
            op,*p=ops[j-4]
            if op=='c':
                n,d=p[0].as_integer_ratio()
                line=f'const_exact (b:=b{j}) (n:={cst(n)}) (d:={d}) (by decide +kernel)'
                arg=''
            else:
                lemma={'add':'add_exact','mul':'mul_sound','neg':'neg_exact'}[op]
                line=lemma+f' (c:=b{j}) '+ ' '.join(f'({proof(i)})' for i in p)+' (by decide +kernel)'
                arg=f' (hz : b{z.i}.covers z) (hu : b{u.i}.covers u)'
            lines.append(f'private theorem c{j} {{z u : ℝ}}{arg} : b{j}.covers (a{j} z u) :=\n  {line}')
        sel='lowerPoint' if which==0 else 'upperPoint'
        pt=f'{name}Box.{sel}'
        expr=f'(Jacobi.pencil x.z).eval (x.z*{pt})'
        signexp='0<'+expr if sign>0 else expr+'<0'
        lemma='positive_of_box' if sign>0 else 'negative_of_box'
        lines.append(f'''theorem sign {{x : Contact.Inputs}} (d : Contact.Sweep.Domain x) : {signexp} := by
  rw [eval_poly]
  have hu : b{u.i}.covers {pt} := b{u.i}.lower_covers (by decide +kernel)
  exact {lemma} (c{a.i} d.z hu) (by decide +kernel)
end {name}{mode}''')
lines+=['end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.OrdinaryBounds']
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealOrdinaryBounds.lean'
out.write_text('\n'.join(lines)+'\n')
