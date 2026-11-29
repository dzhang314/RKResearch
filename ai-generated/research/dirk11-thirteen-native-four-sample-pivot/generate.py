"""Expose the four actual augmented pivot matrices in the shared contact DAG."""
from pathlib import Path
here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-real-contact-signs'/'generate.py'
s=base.read_text()
s=s[:s.index('num0,num1=')]
s=s.replace("    scope['I']=Tape.cast","    scope['I']=Tape.cast\n    pivot_states=[]")
s=s.replace("        A=[list(r)+[u] for r,u in zip(M,b)]",
    "        A=[list(r)+[u] for r,u in zip(M,b)]\n        pivot_states.append([r[:] for r in A])")
s=s.replace("            A[i],A[j]=A[j],A[i]",
    "            A[i],A[j]=A[j],A[i]\n            if i==0: pivot_states.append([r[:] for r in A])")
s=s.replace("        return [r[-1] for r in A],piv",
    "            pivot_states.append([r[:] for r in A])\n        return [r[-1] for r in A],piv")
s=s.replace("return Tape.decl, outputs","return Tape.decl, outputs, pivot_states")
s=s.replace("ops,outputs=symbolic_driver()","ops,outputs,states=symbolic_driver()")
d={'__file__':str(base)};exec(s,d)
ops,regs,b,z=d['ops'],d['regs'],d['b'],d['z']
constant={v[1]:i+4 for i,v in enumerate(ops) if v[0]=='c'}
states=[[[a.i if hasattr(a,'i') else constant[a] for a in row] for row in matrix] for matrix in d['states']]
assert len(states)==6
def reachable(ids, stop=()):
    seen=set()
    def visit(i):
        if i in seen or i in stop:return
        seen.add(i)
        if i<4:return
        op,*vs=ops[i-4]
        if op!='c':
            for v in vs:visit(v)
    for i in ids:visit(i)
    return sorted(seen)
def flat(M):return [i for row in M for i in row]
def symbol(i):return ('Contact.v'+str(regs[i])) if i in regs else 'extra'+str(i)
def rt(i):return symbol(i)+' x'
labels=('z','a','p','r')
lines=["""module

public import RKCert.ReviewedNative.DIRK11FourSamplePivot
public import RKCert.ReviewedNative.DIRK11RealContactSweep

@[expose] public section

namespace RKResearch.Certified.Graded.DualMoment11.FourSample
open RealInterval.IntegerTrace
open scoped Matrix
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 3000
"""]
for i in reachable([i for M in states for i in flat(M)],set(regs)):
    op,*vs=ops[i-4]
    arg='(x : Contact.Inputs)'
    if op=='c':
        a,c=vs[0].as_integer_ratio();out=f'(({a}:ℤ):ℝ)/(({c}:ℤ):ℝ)';arg='(_ : Contact.Inputs)'
    elif op=='add':out=f'{rt(vs[0])}+{rt(vs[1])}'
    elif op=='mul':out=f'{rt(vs[0])}*{rt(vs[1])}'
    elif op=='neg':out=f'-({rt(vs[0])})'
    elif op=='inv':out=f'({rt(vs[0])})⁻¹'
    else:raise ValueError(op)
    lines.append(f'noncomputable def extra{i} {arg} : ℝ := {out}')
for i,M in enumerate(states):
    if i==1:
        lines.append('noncomputable def stage1 (x : Contact.Inputs) : Aug := (stage0 x).swap02')
        continue
    lhs='Matrix.of !['+', '.join('!['+', '.join(rt(j) for j in r[:-1])+']' for r in M)+']'
    rhs='!['+', '.join(rt(r[-1]) for r in M)+']'
    lines.append(f'noncomputable def stage{i} (x : Contact.Inputs) : Aug := ⟨{lhs},{rhs}⟩')
lines.append("""
private theorem parts {X Y : Aug} (left : X.lhs=Y.lhs) (right : X.rhs=Y.rhs) : X=Y := by
  cases X; cases Y; simp_all

theorem swapped (x : Contact.Inputs) : stage1 x=(stage0 x).swap02 := rfl
""")
def cell(idx,old,rhs,used):
    unfold=reachable([idx],set(old))
    consts={j for j in set(unfold)|set(used)|{idx} if j>=4 and ops[j-4][0]=='c'}
    names=list(dict.fromkeys(symbol(i) for i in sorted(set(unfold)|consts) if i>=4))
    local=', '.join(['div_eq_mul_inv','sub_eq_add_neg',*names])
    return f'    · change {rt(idx)}={rhs}\n      first | rfl | (simp only [{local}]; norm_num <;> ring <;> simp)'

for k in range(4):
    dOld=states[k+1];dNew=states[k+2];old=flat(dOld)
    lines.append(f"""theorem step{k} (x : Contact.Inputs) : stage{k+2} x=(stage{k+1} x).stepReset {k} := by
  apply parts
  · ext i j
    fin_cases i <;> fin_cases j""")
    for i in range(4):
        for j in range(4):
            if j==k:
                code='1' if i==k else '0';used=[]
            elif i==k:
                used=[dOld[k][j],dOld[k][k]]
                code=f'{rt(used[0])}/{rt(used[1])}'
            else:
                used=[dOld[i][j],dOld[i][k],dOld[k][j],dOld[k][k]]
                va,vb,vc,vd=map(rt,used);code=f'{va}-{vb}*({vc}/{vd})'
            lines.append(cell(dNew[i][j],old,code,used))
    lines.append('  · funext i\n    fin_cases i')
    for i in range(4):
        if i==k:
            used=[dOld[k][4],dOld[k][k]]
            code=f'{rt(used[0])}/{rt(used[1])}'
        else:
            used=[dOld[i][4],dOld[i][k],dOld[k][4],dOld[k][k]]
            va,vb,vc,vd=map(rt,used);code=f'{va}-{vb}*({vc}/{vd})'
        lines.append(cell(dNew[i][4],old,code,used))
pivs=[states[k+1][k][k] for k in range(4)]
nums=d['table']([d[q] for q in ('Z','A','P','R')])
can=[i for i in reachable(pivs) if i>=4]
support={'c':'const_exact','add':'add_exact','neg':'neg_exact','mul':'mul_sound','inv':'inv_exact'}
for j in can:
    n=regs[j]
    lines.append(f'def b{n} : Box := {b(nums[n])}')
box=lambda i:f'b{regs[i]}' if i>=4 else f'Contact.Sweep.b{i}'
for i,label in enumerate(labels):
    lines.append(f'private theorem c{i} {{x : Contact.Inputs}} (h : Contact.Sweep.Domain x) : '
      +f'({box(i)}).covers ({rt(i)}) := h.{label}')
for j in can:
    n=regs[j];op,*vs=ops[j-4]
    arg=' (h : Contact.Sweep.Domain x)'
    if op=='c':
        a,bnum=vs[0].as_integer_ratio()
        arg=''
        code=f'const_exact (b:=b{n}) (n:={z(a)}) (d:={bnum}) (by decide +kernel)'
    else:
        code=support[op]+f' (c:=b{n})'+''.join(
           f' (c{regs[i]} (x:=x)'+(' h' if i<4 or ops[i-4][0]!='c' else '')+')' for i in vs)+' (by decide +kernel)'
    lines.append(f'private theorem c{n} {{x : Contact.Inputs}}{arg} : b{n}.covers ({rt(j)}) :=\n  {code}')
for k,i in enumerate(pivs):
    sign=nums[regs[i]].sign();assert sign
    lo='positive_of_box' if sign>0 else 'negative_of_box'
    ne="ne'" if sign>0 else 'ne'
    lines.append(f'theorem live{k} {{x : Contact.Inputs}} (h : Contact.Sweep.Domain x) : (stage{k+1} x).lhs {k} {k}≠0 :=\n'
      +f'  ({lo} (c{regs[i]} h) (by decide +kernel)).{ne}')
lines.append("""
/-- The actual first augmented system is solved by the actual final
four inverse coefficients, throughout the guarded real sweep. -/
theorem actual_inverse (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    (stage0 x).solves (stage5 x).rhs := by
  have out : (stage0 x).output=stage5 x := by
    rw [Aug.output,←swapped,←step0,←step1,←step2,←step3]
  rw [←out]
  apply fixed_inverse
  · exact live0 d
  · rw [←swapped,←step0]
    exact live1 d
  · rw [←swapped,←step0,←step1]
    exact live2 d
  · rw [←swapped,←step0,←step1,←step2]
    exact live3 d

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.actual_inverse
""")
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealPivotIngress.lean'
out.write_text('\n'.join(lines).rstrip()+'\n')
print(f'Generated {out} with {len(can)} guard gates; pivots {[regs[i] for i in pivs]}')
