"""Extend, never renumber, the frozen eight-residual straight-line register program with the physical tableau."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from pathlib import Path
import sys,json
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR/'../erk11-seventeen-kernel-root-audit'))
import make_program as M
from finish import build,model
E,Q=M.E,M.Q
A,b,pre,aux=build(M.vars,Q)
eps,(A14,B14,th,sg,S,G,gm,hgap,actL,cs)=model(M.vars[:7],Q,True)
put={};T=[]
def bind(key,v):
 if isinstance(v,(tuple,list)):return [bind(key+':'+str(i),a) for i,a in enumerate(v)]
 assert isinstance(v,E);put[key]=v.i;T.append(v.i);return v.i
bind('A',A);bind('b',b);bind('S',S);bind('G',G);bind('gm',gm);bind('gap',hgap);bind('actL',actL);bind('coeff',cs);bind('sigma',sg)
for n,(_,bb,theta)in enumerate(pre):
 bind('read'+str(n+14),bb);bind('theta'+str(n+14),theta)
c=[sum(row,Q(0))for row in A];bind('clock',c)
bush=Q(12)*sum((w*x**11 for x,w in zip(c,b)),Q(0))-Q(1);bind('twelfth',bush)
need=set(T)|set(M.order)
for i in range(len(M.ops)-1,-1,-1):
 if i not in need:continue
 k,l,r=M.ops[i]
 if k>=2:need.add(l)
 if k in (2,4):need.add(r)
order=M.order+sorted(need-set(M.order));ix={i:j for j,i in enumerate(order)};mapvals={k:ix[v]for k,v in put.items()};const=list(M.consts);encoded=M.ops2.copy()
for i in order[len(M.order):]:
 k,l,r=M.ops[i]
 if k==0:const.append([l,r]);l=len(const)-1;r=0
 if k>=2:l=ix[l];r=ix[r]if k in (2,4) else 0
 encoded.append([k,l,r])
assert encoded[:1304]==M.ops2 and all(0<=l<16384 and 0<=r<16384 for k,l,r in encoded)
N=len(order);W=24;start=1304;AA=[[(mapvals['A:'+str(i)+':'+str(j)] if j<i else 0)for j in range(17)]for i in range(17)];bb=[mapvals['b:'+str(i)]for i in range(17)];cc=[mapvals['clock:'+str(i)]for i in range(17)]
def aan(v):return M.arr(M.arr(r)for r in v)
lines=['import ShortProgram','namespace ERKPhysical',f'def nRegs : Nat := {N}',f'def idsA : Array (Array Nat) := {aan(AA)}',f'def idsB : Array Nat := {M.arr(bb)}',f'def idsC : Array Nat := {M.arr(cc)}',f"def idBush : Nat := {mapvals['twelfth']}",'def lit : Array (Int × Nat) := '+M.arr('('+M.it(a)+', '+str(b)+')'for a,b in const)]
pac=[(k*16384+l)*16384+r for k,l,r in encoded[start:]]
for j in range(0,len(pac),W):lines.append(f'def tail{j//W} : Array Nat := '+M.arr(pac[j:j+W]))
lines += [f'def opcode (i : Nat) : Nat := if i<{start} then ERKShort.opcode i else match (i-{start})/{W} with']+[f' | {j//W} => tail{j//W}[(i-{start})%{W}]!'for j in range(0,len(pac),W)]+[' | _ => 0','end ERKPhysical','']
write_generated((DIR/'PhysicalProgram.lean'), '\n'.join(lines))
write_generated((DIR/'named.json'), json.dumps(mapvals,separators=(',',':'))+'\n')
write_generated((DIR/'generated-mapping.json'), json.dumps({'literal':const,'operations':encoded,'parameters':M.out,'A':AA,'b':bb,'c':cc,'bush':mapvals['twelfth']},separators=(',',':'))+'\n')
print('physical program',N,'registers,',len(pac),'new,',sum(k==5 for k,l,r in encoded),'distinct formal inverse sites,',len(put),'named underlying values; original 1304 registers retained verbatim.')
