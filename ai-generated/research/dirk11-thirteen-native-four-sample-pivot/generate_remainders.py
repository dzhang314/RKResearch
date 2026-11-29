"""Extract exact polynomial quotient/remainder witnesses from the contact DAG."""
from pathlib import Path
here=Path(__file__).resolve().parent
base=here/'generate.py'
s=base.read_text()
# Reuse the actual augmented-pivot instrumentation and shared register mapping.
s=s[:s.index('lines=[')]
a='d={'
i=s.index(a)
s=s[:i]+'''s=s.replace("    pivot_states=[]", """    pivot_states=[]
    divisions=[]
    def exact_rem(P,Q):
        terms=P[:]
        quo=[Tape.cast(0)]*max(0,len(P)-len(Q)+1)
        for j in range(len(terms)-1,len(Q)-2,-1):
            v=terms[j]
            quo[j-len(Q)+1]=v
            for k,q in enumerate(Q[:-1]):terms[j-len(Q)+1+k]-=v*q
        R=terms[:len(Q)-1]+[Tape.cast(0)]*max(0,len(Q)-1-len(terms))
        divisions.append((P[:],Q[:],R[:],quo))
        return R
    scope['rem']=exact_rem
    muls=[]
    def tagged_mul(P,Q):
        out=mul(P,Q)
        muls.append((P[:],Q[:],out[:]))
        return out
    scope['mul']=tagged_mul""")
s=s.replace('return Tape.decl, outputs, pivot_states','return Tape.decl, outputs, pivot_states, divisions, muls')
s=s.replace('ops,outputs,states=symbolic_driver()','ops,outputs,states,divisions,muls=symbolic_driver()')
'''+s[i:]
lab={'__file__':str(base)};exec(s,lab)
d,ops,regs,states,constant=(lab[k] for k in ['d','ops','regs','states','constant'])
def get(v):return v.i if hasattr(v,'i') else constant[v]
entries=[tuple([get(v) for v in j] for j in row) for row in d['divisions']]
assert len(entries)==7
reachable,flat,symbol=[lab[k] for k in ['reachable','flat','symbol']]
old=reachable([i for M in states for i in flat(M)],set(regs))
old_symbols=set(old)|set(regs)

lines=["""module

public import RKCert.ReviewedNative.DIRK11RealPivotIngress
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace RKResearch.Certified.Graded.DualMoment11.FourSample
open RealInterval.IntegerTrace
open Polynomial
open scoped Polynomial
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
"""]
def symbol(i):
    if i in regs:return 'Contact.v'+str(regs[i])
    if i in old_symbols:return 'extra'+str(i)
    return 'remReg'+str(i)
rt=lambda i: symbol(i)+' x'
for i in reachable([v for E in entries for vec in E for v in vec],old_symbols):
    op,*vs=ops[i-4]
    arg='(x : Contact.Inputs)'
    if op=='c':
        a,c=vs[0].as_integer_ratio();out=f'(({a}:ℤ):ℝ)/(({c}:ℤ):ℝ)';arg='(_ : Contact.Inputs)'
    elif op=='add':out=f'{rt(vs[0])}+{rt(vs[1])}'
    elif op=='mul':out=f'{rt(vs[0])}*{rt(vs[1])}'
    elif op=='neg':out=f'-({rt(vs[0])})'
    elif op=='inv':out=f'({rt(vs[0])})⁻¹'
    else:raise ValueError(op)
    lines.append(f'noncomputable def remReg{i} {arg} : ℝ := {out}')

def poly(vec):
    if not vec:return '(0:ℝ[X])'
    return '+'.join(f'C ({rt(d)})'+('' if n==0 else '*X' if n==1 else '*X^'+str(n)) for n,d in enumerate(vec))
def display(name,vec):
    lines.append(f'noncomputable def {name} (x : Contact.Inputs) : ℝ[X] := {poly(vec)}')
divisors=[T for P,T,R,K in entries]
assert all(t==divisors[0] for t in divisors)
display('modulus',divisors[0])
for i,(P,T,R,K) in enumerate(entries):
    display(f'polyIn{i}',P)
    display(f'polyOut{i}',R)
    display(f'quotient{i}',K)
    consts={j for j in [*P,*T,*R,*K] if j>=4 and ops[j-4][0]=='c'}
    unfolded=[symbol(j) for j in sorted(set(reachable(R+K,set(P+T)))|consts) if j>=4]
    defs=', '.join([f'polyIn{i}',f'polyOut{i}',f'quotient{i}','modulus',
        'eval_add','eval_C','eval_mul','eval_X','eval_pow',*unfolded])
    lines.append(f"""theorem reduction{i} (x : Contact.Inputs) (u : ℝ) :
    (polyIn{i} x).eval u=(polyOut{i} x).eval u+(quotient{i} x).eval u*(modulus x).eval u := by
  simp only [{defs}]
  norm_num <;> ring <;> simp
""")
    lines.append(f"""theorem sample{i} {{x : Contact.Inputs}} {{u : ℝ}} (h : (modulus x).eval u=0) :
    (polyIn{i} x).eval u=(polyOut{i} x).eval u := by
  rw [reduction{i},h,mul_zero,add_zero]
""")

inverse=[row[-1] for row in states[-1]]
display('inversePolynomial',inverse)
for i,name in zip(range(4,7),('hSource','deltaSource','momentSource')):
    P=[f for f,g,k in d['muls'] if [get(x) for x in g]==inverse
        and [get(x) for x in k]==entries[i][0]]
    assert len(P)==1, (i,len(P))
    Q=[get(x) for x in P[0]]
    display(name,Q)
    P=entries[i][0]
    consts={j for j in P+Q+inverse if j>=4 and ops[j-4][0]=='c'}
    opened=[symbol(j) for j in sorted(set(reachable(P,set(Q+inverse)))|consts) if j>=4]
    rewrite=', '.join([f'polyIn{i}',name,'inversePolynomial',
        'eval_add','eval_C','eval_mul','eval_X','eval_pow',*opened])
    lines.append(f"""theorem product{i} (x : Contact.Inputs) (u : ℝ) :
    (polyIn{i} x).eval u=({name} x).eval u*(inversePolynomial x).eval u := by
  simp only [{rewrite}]
  norm_num <;> ring <;> simp
""")
lines.append('end RKResearch.Certified.Graded.DualMoment11.FourSample')
for i in range(len(entries)):
    lines.append(f'#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction{i}')
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealRemainderIngress.lean'
out.write_text('\n'.join(lines).rstrip()+'\n')
print('Generated',len(entries),'quotient/remainder witness pairs')
