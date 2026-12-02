"""Offline rational SSA ingress for a later native kernel certificate, not Lean evidence."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import argparse,json,os,sys
R=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
P=R/'erk12-f9-offmesh-interleaved-repeat-twelve'
assert sha256((P/'MANIFEST.sha256').read_bytes()).hexdigest()=='dbf63353acd9a9101f0c666e6408ea8ab0495a163ff77ebfbd8e8bd7a51d8fb6'
for line in (P/'MANIFEST.sha256').read_text().splitlines():
    h,f=line.split('  ')
    assert sha256((P/f).read_bytes()).hexdigest()==h,f
sys.path.insert(0,str(P))
from bound import CENTRE,unpack,A_FIXED,ORDER,AD,Q as AQ
from gates import core
from flint import arb,ctx

class Tape:
    def __init__(self):self.lines=[];self.memo={};self.const=[];self.Q={};self.guards=set()
    def node(self,op,l,r=0):
        t=(op,l,r)
        if t not in self.memo:self.memo[t]=len(self.lines);self.lines.append(t)
        return E(self,self.memo[t])
    def put(self,x):
        if isinstance(x,E):
            assert x.t is self
            return x
        assert not isinstance(x,float)
        q=Q(x)
        if q not in self.Q:self.Q[q]=len(self.const);self.const.append((q.numerator,q.denominator))
        return self.node(0,self.Q[q])
    def guard(self,x):self.guards.add(self.put(x).i)
class E:
    __slots__=('t','i')
    def __init__(self,t,i):self.t,self.i=t,i
    def __add__(a,b):
        b=a.t.put(b);return a.t.node(2,min(a.i,b.i),max(a.i,b.i))
    __radd__=__add__
    def __neg__(a):return a.t.node(3,a.i)
    def __sub__(a,b):return a+-a.t.put(b)
    def __rsub__(a,b):return a.t.put(b)+-a
    def __mul__(a,b):
        b=a.t.put(b);return a.t.node(4,min(a.i,b.i),max(a.i,b.i))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=a.t.put(b);a.t.guard(b);return a*a.t.node(5,b.i)
    def __rtruediv__(a,b):return a.t.put(b)/a
    def __pow__(a,n):
        assert n>=0 and isinstance(n,int)
        if n==0:return a.t.put(1)
        if n==1:return a
        b=a**(n//2)
        return b*b if n%2==0 else a*b*b

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path)
    opt=p.parse_args()
    t=Tape()
    q=[t.node(1,j)for j in range(8)]
    f,dat=core(unpack(q[:6],t.put),ORDER,t.put(A_FIXED),t.put,t.guard)
    out=[x.i for x in f+q[6:]]
    used=set(out)|t.guards
    for i,(op,l,r) in reversed(list(enumerate(t.lines))):
        if i not in used:continue
        if op in (2,3,4,5):used.add(l);assert l<i
        if op in (2,4):used.add(r);assert r<i
    ren={i:j for j,i in enumerate(sorted(used))}
    ss=[]
    for i in sorted(used):
        op,l,r=t.lines[i]
        ss.append((op,ren[l]if op>=2 else l,ren[r]if op in (2,4)else r))
    guard=sorted(ren[i]for i in t.guards)
    target=[ren[i]for i in out]
    ctx.prec=900
    C=[AQ(Q(x))for x in CENTRE]+[arb(0),arb(0)]
    v=[]
    for op,l,r in ss:
        if op==0:v.append(AQ(Q(*t.const[l])))
        elif op==1:v.append(C[l])
        elif op==2:v.append(v[l]+v[r])
        elif op==3:v.append(-v[l])
        elif op==4:v.append(v[l]*v[r])
        else:
            assert op==5 and 0 not in v[l]
            v.append(1/v[l])
    assert all(0 not in v[i]for i in guard)
    F,_=core(unpack([AD(x)for x in C[:6]],AD),ORDER,AD(A_FIXED),AD)
    assert all(x.value.overlaps(v[i])for x,i in zip(F,target[:6],strict=True))
    assert all(v[i].is_zero()for i in target[6:])
    assert len(ss)<16384 and len(t.const)<16384
    print('Padded six actual root equations:',len(ss),'SSA registers,',len(t.const),'rational constants,',len(guard),'live nonzero guards')
    print('All six source bindings compared at the original rational centre; both dummy outputs are exact zero')
    if opt.output is not None:
        d=dict(arity=8,constants=t.const,centre=list(CENTRE)+['0','0'],ops=ss,outputs=target,guards=guard,
               source_hash=sha256((P/'gates.py').read_bytes()).hexdigest())
        opt.output.write_text(json.dumps(d,separators=(',',':'))+'\n')
if __name__=='__main__':main()
