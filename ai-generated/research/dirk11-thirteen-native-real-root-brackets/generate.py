"""Generate native exact signed brackets for the three real prefix equations."""
from pathlib import Path

here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-real-contact-signs'/'generate.py'
scope={'__file__':str(base)}
s=base.read_text()
exec(s[:s.index('num0,num1=')],scope)
ops=scope['ops']; out=scope['outputs']; I=scope['I']; b=scope['b']; z=scope['z']
T=type(out['contact'])
u=T.node(('u',)); v=T.node(('v',))
labels=('z','a','p','r','u','v')
prefixes={k:[out[k+str(j)] for j in range(5 if k=='Q' else 4)] for k in 'QPF'}
def evalpoly(cs,w):
    h=T.cast(0)
    for c in reversed(cs): h=h*w+c
    return h

def divided(cs,x,y):
    return sum(c*sum(x**i*y**(j-i-1) for i in range(j))
               for j,c in enumerate(cs) if j)

for k in 'PF': prefixes[k].append(T.cast(0))
targets={k:(evalpoly(cs,u).i,divided(cs,u,v).i) for k,cs in prefixes.items()}
inputs={0,1,2,3,u.i,v.i}
def live(targets,stops=()):
    got=set()
    def walk(i):
        if i in got or i in stops:return
        got.add(i)
        if i in inputs:return
        op,*vs=ops[i-4]
        if op!='c':
            for q in vs: walk(q)
    for j in targets: walk(j)
    return sorted(got)

reach=live([i for ts in targets.values() for i in ts]+[c.i for cs in prefixes.values() for c in cs])
lines=["""module

public import RKCert.ReviewedNative.DIRK11RootBrackets
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
open Polynomial
open scoped Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

structure Inputs where
  z : ℝ
  a : ℝ
  p : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
"""]
pos=dict(zip([0,1,2,3,u.i,v.i],labels))
for j,name in pos.items():
    lines.append(f'def v{j} (x : Inputs) := x.{name}')
for j in reach:
    if j in inputs:continue
    op,*vs=ops[j-4]
    arg='(x : Inputs)'
    if op=='c':
        n,d=vs[0].as_integer_ratio();val=f'(({n}:ℤ):ℝ)/(({d}:ℤ):ℝ)';arg='(_ : Inputs)'
    elif op=='add':val=f'v{vs[0]} x+v{vs[1]} x'
    elif op=='mul':val=f'v{vs[0]} x*v{vs[1]} x'
    elif op=='neg':val=f'-(v{vs[0]} x)'
    elif op=='inv':val=f'(v{vs[0]} x)⁻¹'
    else:raise ValueError(op)
    lines.append(f'noncomputable def v{j} {arg} : ℝ := {val}')
for k,cs in prefixes.items():
    n=[c.i for c in cs];m,d=targets[k]
    a=' '.join(f'(v{j} x)' for j in n)
    diffs=' '.join(f'(v{j} x)' for j in n[1:])
    lines.append(f'noncomputable def {k} (x : Inputs) := quartic {a}')
    lines.append(f'noncomputable def slope{k} (x : Inputs) := dividedDifference {diffs} x.u x.v')
    stops={j for j in n if j in inputs or ops[j-4][0]!='c'}
    steps=live([m],stops)+[j for j in n if j not in stops]
    steps=sorted(set(steps))
    sr=' '.join(',v'+str(j) for j in steps).replace(' ','')
    lines.append(f'theorem eval{k} (x : Inputs) : ({k} x).eval x.u=v{m} x := by\n'+
        f'  simp only [{k},quartic_eval{sr}]\n  norm_num <;> ring <;> simp')
    steps=live([d],stops)+[j for j in n[1:] if j not in stops]
    steps=sorted(set(steps))
    sr=''.join(',v'+str(j) for j in steps)
    lines.append(f'theorem slope{k}_eq (x : Inputs) : slope{k} x=v{d} x := by\n'+
        f'  simp only [slope{k},dividedDifference{sr}]\n  norm_num <;> ring <;> simp')

full=[scope[k] for k in ('Z','A','P','R')]
grids=[('Full',full),('Left',scope['end_inputs'](0)),('Right',scope['end_inputs'](1))]
support={'c':'const_exact','add':'add_exact','neg':'neg_exact','mul':'mul_sound','inv':'inv_exact'}
def table(reachable,args):
    nums=dict(zip([0,1,2,3,u.i,v.i],args))
    for j in reachable:
        if j in inputs: continue
        op,*vs=ops[j-4];val=[nums[n] for n in vs] if op!='c' else vs
        if op=='c': box=I(val[0])
        elif op=='add': box=val[0]+val[1]
        elif op=='neg': box=-val[0]
        elif op=='mul': box=val[0]*val[1]
        elif op=='inv': box=val[0].inverse()
        else: raise ValueError(op)
        nums[j]=box
    return nums

def mkcase(ns,k,mode,args,target):
    live_nodes=live([target])
    nums=table(live_nodes,args)
    sg=nums[target].sign()
    assert sg, (ns,k,mode,nums[target])
    print(ns,k,mode,'gates',len(live_nodes),'sign',sg)
    lines.append(f'namespace {ns}{k}{mode}\n')
    for j in sorted(nums):
        lines.append(f'def b{j} : Box := {b(nums[j])}')
    lines.append('structure Domain (x : Inputs) : Prop where')
    for i,name in pos.items():
        lines.append(f'  {name} : b{i}.covers x.{name}')
    for i,name in pos.items():
        if i in live_nodes:
            lines.append(f'private theorem c{i} {{x : Inputs}} (h : Domain x) : b{i}.covers (v{i} x) := h.{name}')
    for j in live_nodes:
        if j in inputs:continue
        op,*vs=ops[j-4]
        if op=='c':
            a,d=vs[0].as_integer_ratio()
            proof=f'{support[op]} (b:=b{j}) (n:={z(a)}) (d:={d}) (by decide +kernel)'
            arg=''
        else:
            arg=' (h : Domain x)'
            proof=support[op]+f' (c:=b{j})'+''.join(
                f' (c{i} (x:=x)'+(' h' if i in inputs or ops[i-4][0]!='c' else '')+')' for i in vs
            )+' (by decide +kernel)'
        lines.append(f'private theorem c{j} {{x : Inputs}}{arg} : b{j}.covers (v{j} x) :=\n  {proof}')
    read=f'({k} x).eval x.u' if mode!='Slope' else f'slope{k} x'
    rewrite=f'eval{k}' if mode!='Slope' else f'slope{k}_eq'
    fact=f'{read}<0' if sg<0 else f'0<{read}'
    lemma='negative_of_box' if sg<0 else 'positive_of_box'
    lines.append(f'theorem sign {{x : Inputs}} (h : Domain x) : {fact} := by\n'+
       f'  rw [{rewrite}]\n  exact {lemma} (c{target} h) (by decide +kernel)')
    if ns=='Full' and mode=='Slope':
        lines.append("""
section Flow
variable {X : Type*} [TopologicalSpace X] {f : X → Inputs}
  (cz : Continuous (fun q => (f q).z)) (ca : Continuous (fun q => (f q).a))
  (cp : Continuous (fun q => (f q).p)) (cr : Continuous (fun q => (f q).r))
  (cu : Continuous (fun q => (f q).u)) (cv : Continuous (fun q => (f q).v))
  (D : ∀ q, Domain (f q))
include cz ca cp cr cu cv D
""")
        flow=live([c.i for c in prefixes[k]])
        arg='cz ca cp cr cu cv D'
        for j in flow:
            if j in inputs:proof='c'+pos[j]
            else:
                op,*vs=ops[j-4]
                if op=='c': proof='continuous_const'
                elif op=='neg': proof=f'(d{vs[0]} {arg}).neg'
                elif op in ('add','mul'):
                    proof=f'(d{vs[0]} {arg}).{op} (d{vs[1]} {arg})'
                elif op=='inv':
                    proof=f'''(d{vs[0]} {arg}).inv₀
      (fun q => (inv_sound (c{vs[0]} (D q)) (by decide +kernel : reciprocal b{vs[0]} b{j})).2)'''
                else: raise ValueError(op)
            lines.append(f'private theorem d{j} : Continuous (fun q => v{j} (f q)) :=\n  {proof}')
        lines.append(f'theorem continuity : Continuous (fun q => ({k} (f q)).eval (f q).u) := by')
        lines.append(f'  simp only [{k},quartic_eval]')
        roots=[f'(d{c.i} {arg})' for c in prefixes[k]]
        flow_term=roots[0]
        for p,cq in enumerate(roots[1:],1):
            flow_term=f'({flow_term}).add ({cq}.mul '+('cu' if p==1 else f'(cu.pow {p})')+')'
        lines.append('  exact '+flow_term)
        lines.append('end Flow')
    lines.append(f'end {ns}{k}{mode}')
for ns,grid in grids:
    for i,k in enumerate('QPF',1):
        root=grid[i]
        m,d=targets[k]
        mkcase(ns,k,'Low',grid+[root.point(0),root],m)
        mkcase(ns,k,'High',grid+[root.point(1),root],m)
        mkcase(ns,k,'Slope',grid+[root,root],d)
lines.append('end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix')
for ns,_ in grids:
    for k in 'QPF':
        for typ in ('Low','High','Slope'):
            lines.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.'+ns+k+typ+'.sign')
outp=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealRootBracketData.lean'
outp.write_text('\n'.join(lines).rstrip()+'\n')
