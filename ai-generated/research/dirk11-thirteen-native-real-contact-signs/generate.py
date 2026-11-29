"""Emit the Lean contact circuit and exact proof-carrying endpoint enclosures.

Run from any working directory with Python 3. The emitted file is deterministic;
the Lean kernel checks the integer inequalities on the emitted shared circuit.
"""
from fractions import Fraction as F
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO

here=Path(__file__).resolve().parent
source=here.parent/'dirk11-thirteen-real-triangular-ingress'/'audit_intervals.py'
raw_source=source.read_text()

def real_interval_driver():
    context={}
    with redirect_stdout(StringIO()):
        exec(raw_source[:raw_source.index('def cardinal(')],context)
    return context

def symbolic_driver():
    src=raw_source
    scope={}
    exec(src[:src.index('Z=I(')],scope)
    ev,add,sub,mul,sc,divlin,rem,integ,deriv=(scope[k] for k in
        ('ev','add','sub','mul','sc','divlin','rem','integ','deriv'))
    J4,J5=scope['J4'],scope['J5']
    class Tape:
        __slots__=('i','val')
        decl=[]
        memo={}
        @staticmethod
        def node(term,val=None):
            if term in Tape.memo:return Tape.memo[term]
            x=Tape(len(Tape.decl)+4,val);Tape.decl.append(term);Tape.memo[term]=x
            return x
        def __init__(self,i,v):self.i=i;self.val=v
        @staticmethod
        def cast(x):
            if isinstance(x,Tape):return x
            f=F(x);return Tape.node(('c',f),f)
        def add(x,y):
            y=Tape.cast(y)
            if x.val==0:return y
            if y.val==0:return x
            if x.val is not None and y.val is not None:return Tape.cast(x.val+y.val)
            return Tape.node(('add',*sorted((x.i,y.i))))
        __add__=__radd__=add
        def __neg__(x):
            if x.val is not None:return Tape.cast(-x.val)
            return Tape.node(('neg',x.i))
        def __sub__(x,y):return x+-Tape.cast(y)
        def __rsub__(x,y):return Tape.cast(y)+-x
        def __mul__(x,y):
            y=Tape.cast(y)
            if x.val==0 or y.val==0:return Tape.cast(0)
            if x.val==1:return y
            if y.val==1:return x
            if x.val is not None and y.val is not None:return Tape.cast(x.val*y.val)
            return Tape.node(('mul',*sorted((x.i,y.i))))
        __rmul__=__mul__
        def __truediv__(x,y):return x*Tape.cast(y).inverse()
        def __rtruediv__(x,y):return Tape.cast(y)*x.inverse()
        def inverse(x):
            if x.val is not None:return Tape.cast(1/x.val)
            return Tape.node(('inv',x.i))
        def __pow__(x,k):
            if k==0:return Tape.cast(1)
            if k==1:return x
            u=x**(k//2);return u*u*(x if k%2 else 1)

    scope['I']=Tape.cast
    def solve(M,b):
        A=[list(r)+[u] for r,u in zip(M,b)]
        piv=[]
        for i,j in enumerate((2,1,2,3)):
            A[i],A[j]=A[j],A[i]
            v=A[i][i];piv.append(v)
            A[i]=[u/v for u in A[i]]
            A[i][i]=Tape.cast(1)
            for j in range(4):
                if j!=i:
                    v=A[j][i]
                    A[j]=[u-v*w for u,w in zip(A[j],A[i])];A[j][i]=Tape.cast(0)
        return [r[-1] for r in A],piv
    scope['solve']=solve
    # No comparisons on symbolic inputs. Numeric guard expressions are
    # retained as tagged output registers, checked independently in Lean.
    s=src[src.index('def marked('):src.index('def box(')]
    s=s.replace('    assert all(k.sign() for k in guards),guards\n','').replace('    if verbose:print("r,s,tau=",r,s,tau,"core guards",\'\'.join(pem(guards)),"nu",nu)\n','')
    s=s.replace('return ev(Gamma,s),(S,P,Pg,Gamma,R,eps,nu,la,hc,r,s,tau)','return ev(Gamma,s),(s,tau),guards')
    c=src[src.index('def clock('):src.index('def conditional(')].replace(' assert z.sign() and j4.sign()','')
    c=c.replace(';j5=ev(J5,z);',';j5=ev(J5,z)')
    exec(c,scope);exec(s,scope)
    clock,cond,first,marked=(scope[k] for k in ('clock','conditional','first','marked'))
    z,a,p,r=(Tape(j,None) for j in range(4))
    A=clock(z);S=divlin(A,a);P=cond(S);R=first(a,p,S)[0]
    outputs={'aroot':ev(A,a),'proot':ev(P,p),'rroot':ev(R,r)}
    for name,f,x in [('a',A,a),('p',P,p),('r',R,r)]:
        outputs[name+'diff']=ev(deriv(f),x)
    final,(s,t),guard=marked(z,a,p,r)
    outputs.update(contact=final, second=s, third=t)
    for j,x in enumerate(guard): outputs[f'guard{j}']=x
    for name,pcs in [('Q',A),('P',P),('F',R)]:
        for j,w in enumerate(pcs): outputs[f'{name}{j}']=w
    return Tape.decl, outputs

ops,outputs=symbolic_driver()
engine=real_interval_driver()
I=engine['I']; Z=engine['Z']; A=engine['A']; P=engine['P']; R=engine['R']
def end_inputs(j):
    z=Z.point(j)
    Q=engine['clock'](z); a=engine['refine'](Q,A,10**12)
    S=engine['divlin'](Q,a); p=engine['refine'](engine['conditional'](S),P,10**20)
    r=engine['refine'](engine['first'](a,p,S)[0],R,10**28)
    return [z,a,p,r]

wanted=[outputs['contact'].i]
inputs=set(range(4))
def visit(i):
    if i in inputs:return
    inputs.add(i)
    op,*vals=ops[i-4]
    if op!='c':
        for j in vals:visit(j)
for i in wanted:visit(i)
regs={j:i for i,j in enumerate(sorted(inputs))}
raw=inputs
def z(n):
    return f'({n})' if n<0 else str(n)
def b(v):
    return f'⟨{v.l},{v.u}⟩'
def table(ins):
    nodes=list(ins)
    for j in sorted(inputs)[4:]:
        op,*jj=ops[j-4]
        vs=[nodes[regs[k]] for k in jj] if op!='c' else jj
        if op=='c': v=I(vs[0])
        elif op=='add': v=vs[0]+vs[1]
        elif op=='neg': v=-vs[0]
        elif op=='mul': v=vs[0]*vs[1]
        elif op=='inv': v=vs[0].inverse()
        else: raise RuntimeError(op)
        nodes.append(v)
    return nodes

num0,num1=table(end_inputs(0)),table(end_inputs(1))
count=len(regs)
domain=('z','a','p','r')
lines=["""module
public import RKCert.ReviewedNative.DIRK11IntegerTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace
namespace Contact

structure Inputs where
  z : ℝ
  a : ℝ
  p : ℝ
  r : ℝ
"""]
for idx,name in enumerate(domain):
    lines.append(f'def v{idx} (x : Inputs) := x.{name}')
support={'c':'const_exact','add':'add_exact','neg':'neg_exact','mul':'mul_sound','inv':'inv_exact'}
for idx,j in enumerate(sorted(raw)[4:]):
    if regs[j]>=count:break
    op,*vs=ops[j-4]
    if op=='c':
        n,d=vs[0].as_integer_ratio()
        val=f'(({n}:ℤ):ℝ)/(({d}:ℤ):ℝ)'
        arg='(_:Inputs)'
    else:
        vs=[regs[v] for v in vs];a=f'v{vs[0]} x'
        arg='(x:Inputs)'
        if op=='neg':val=f'-({a})'
        elif op=='inv':val=f'({a})⁻¹'
        elif op=='add':val=f'{a}+v{vs[1]} x'
        elif op=='mul':val=f'{a}*v{vs[1]} x'
        else:raise ValueError(op)
    lines.append(f'noncomputable def v{regs[j]} {arg} : ℝ := {val}')
for yi,numbers in enumerate([num0,num1]):
    lines.append(f'namespace End{yi}')
    for i,v in enumerate(numbers[:count]):
        lines.append(f'def b{i} : Box := {b(v)}')
    lines.append('structure Domain (x : Inputs) : Prop where')
    for i,name in enumerate(domain):
        lines.append(f'  {name} : b{i}.covers x.{name}')
    for i,name in enumerate(domain):
        lines.append(f'private theorem c{i} {{x : Inputs}} (h : Domain x) : b{i}.covers (v{i} x) := h.{name}')
    for j in sorted(raw)[4:]:
        idx=regs[j]
        if idx>=count:break
        op,*vs=ops[j-4]
        if op=='c':
            n,d=vs[0].as_integer_ratio()
            code=f'{support[op]} (b:=b{idx}) (n:={z(n)}) (d:={d}) (by decide +kernel)'
            arg=''
        else:
            arg=' (h : Domain x)'
            code=support[op]+f' (c:=b{idx})'+''.join(f' (c{regs[k]} (x:=x)'+(' h' if k<4 or ops[k-4][0]!='c' else '')+')' for k in vs)+' (by decide +kernel)'
        lines.append(f'private theorem c{idx} {{x : Inputs}}{arg} : b{idx}.covers (v{idx} x) :=\n  {code}')
    final=regs[outputs['contact'].i]
    if final<count:
        sense='v'+str(final)+' x<0' if yi==0 else '0<v'+str(final)+' x'
        tail='negative_of_box' if yi==0 else 'positive_of_box'
        lines.append(f'theorem sign {{x : Inputs}} (h : Domain x) : {sense} :=\n  {tail} (c{final} h) (by decide +kernel)')
    lines.append(f'end End{yi}')
final=regs[outputs['contact'].i]
if final<count:
    lines.append('noncomputable def value (x : Inputs) := v'+str(final)+' x')
    lines.append('theorem left  {x : Inputs} (h : End0.Domain x) : value x < 0 := End0.sign h')
    lines.append('theorem right {x : Inputs} (h : End1.Domain x) : 0 < value x := End1.sign h')
lines.append('end Contact\nend RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace\n')
if final<count:
    lines.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.left')
    lines.append('#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.right')
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealContactSigns.lean'
out.write_text('\n'.join(lines)+'\n')
print("Generated",out,len(lines),"declaration lines",count,"registers")
