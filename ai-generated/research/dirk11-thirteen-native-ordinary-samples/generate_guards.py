"""Expose the exact scalar live guards on the full contact sweep."""
from pathlib import Path
here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-real-contact-signs'/'generate.py'
scope={'__file__':str(base)}
s=base.read_text()
exec(s[:s.index('num0,num1=')],scope)
ops,regs,table,b,z=[scope[k] for k in ('ops','regs','table','b','z')]
nums=table([scope[k] for k in ('Z','A','P','R')])
targets={'parameter':2,'pPlusSix':74,'twoPPlusThree':106,'denomH':79,
         'BAtOne':131,'BAtR':114,'secondLeading':125}
rev={j:i for i,j in regs.items()}
live=set()
def check(i):
    if i in live:return
    live.add(i)
    if i>=4:
        op,*vs=ops[i-4]
        if op!='c':
            for j in vs:check(j)
for v in targets.values():check(rev[v])

lines=["""module

public import RKCert.ReviewedNative.DIRK11RealContactSweep

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.OrdinaryGuards
"""]
for i in sorted(live):
    j=regs[i]
    if i<4:
        name=('z','a','p','r')[i]
        lines.append(f'private theorem c{j} {{x : Inputs}} (h : Sweep.Domain x) : Sweep.b{j}.covers (v{j} x) := h.{name}')
        continue
    lines.append(f'def b{j} : Box := {b(nums[j])}')
    op,*vs=ops[i-4]
    if op=='c':
        a,d=vs[0].as_integer_ratio()
        arg=''
        proof=f'const_exact (b:=b{j}) (n:={z(a)}) (d:={d}) (by decide +kernel)'
    else:
        arg=' (h : Sweep.Domain x)'
        names={'add':'add_exact','neg':'neg_exact','mul':'mul_sound','inv':'inv_exact'}
        proof=names[op]+f' (c:=b{j})'+''.join(
            f' (c{regs[k]} (x:=x)'+(' h' if k<4 or ops[k-4][0]!='c' else '')+')' for k in vs
        )+' (by decide +kernel)'
    lines.append(f'private theorem c{j} {{x : Inputs}}{arg} : b{j}.covers (v{j} x) :=\n  {proof}')
for name,j in targets.items():
    sg=nums[j].sign();assert sg
    lem='negative_of_box' if sg<0 else 'positive_of_box'
    ne='ne' if sg<0 else "ne'"
    lines.append(f'theorem {name} {{x : Inputs}} (h : Sweep.Domain x) : v{j} x≠0 :=\n  ({lem} (c{j} h) (by decide +kernel)).{ne}')
lines.append('end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.OrdinaryGuards')
lines.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.OrdinaryGuards.secondLeading')
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealOrdinaryGuards.lean'
out.write_text('\n'.join(lines).rstrip()+'\n')
print(f'Generated {len(live)} exact old ordinary guard gates')
