import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from physical_gen import *
Z,O=Q(0),Q(1);zid,oid,nid,q12=[ix[q.i]for q in [Z,O,Q(-1),Q(12)]]
def addr(t):return ix[t.i]
def rel(op,out,a,b):
 u,v,w=map(addr,(out,a,b));k,l,r=encoded[u]
 if k==op and (l,r)in((v,w),(w,v))and max(v,w)<u:return True
 if op==2:return v==zid and u==w or w==zid and u==v
 return (v==zid or w==zid)and u==zid or v==oid and u==w or w==oid and u==v
def add(a,b):o=a+b;assert rel(2,o,a,b),(o.i,a.i,b.i);return o
def mul(a,b):o=a*b;assert rel(4,o,a,b),(o.i,a.i,b.i);return o
sums=[];powers=[];term=[];qsum=Z;wpart=[zid]
for i,row in enumerate(A):
 par0=[zid];tot=Z
 for j in range(17):
  tot=add(tot,row[j]if j<i else Z);par0.append(addr(tot))
 assert tot.i==c[i].i;sums.append(par0)
 po=O;par1=[oid]
 if addr(b[i])!=zid:
  for j in range(11):po=mul(po,c[i]);par1.append(addr(po))
 else:po=Z;par1+=[zid]*11
 powers.append(par1)
 te=mul(b[i],po);term.append(addr(te));qsum=add(qsum,te);wpart.append(addr(qsum))
tw=mul(Q(12),qsum);assert addr(add(tw,Q(-1)))==mapvals['twelfth']
t=['import PhysicalProgram','namespace ERKPhysical',f'def zeroId : Nat := {zid}',f'def oneId : Nat := {oid}',f'def minusId : Nat := {nid}',f'def twelveId : Nat := {q12}',f'def scaledId : Nat := {addr(tw)}',
'def sid : Array (Array Nat) := '+aan(sums),'def pid : Array (Array Nat) := '+aan(powers),'def tid : Array Nat := '+M.arr(term),'def wid : Array Nat := '+M.arr(wpart),'''
def af (i j : Nat) : Nat := if j<i then (idsA[i]!)[j]! else zeroId
def sf (i j : Nat) := (sid[i]!)[j]!
def pf (i j : Nat) := (pid[i]!)[j]!
def kind (i : Nat) := opcode i/(16384*16384)
def left (i : Nat) := opcode i/16384%16384
def right (i : Nat) := opcode i%16384
def instOK (k o a b : Nat) : Bool := decide (kind o=k ∧ a<o ∧ b<o ∧
     ((left o=a ∧ right o=b) ∨ (left o=b ∧ right o=a)))
def addOK (o a b : Nat) : Bool := instOK 2 o a b || decide ((a=zeroId ∧ o=b) ∨ (b=zeroId ∧ o=a))
def mulOK (o a b : Nat) : Bool := instOK 4 o a b || decide
    (((a=zeroId ∨ b=zeroId) ∧ o=zeroId) ∨ (a=oneId ∧ o=b) ∨ (b=oneId ∧ o=a))
end ERKPhysical''']
write_generated((DIR/'BindData.lean'), '\n'.join(t)+'\n')
ps=[]
for base in range(17):
 p=DIR/f'BindRow{base:02}.lean';ps.append(p.stem)
 write_generated(p, f'''import BindData
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_{base} : (List.finRange 17).all (fun j=>addOK (sf {base} (j.val+1)) (sf {base} j.val) (af {base} j.val))=true ∧
   (idsB[{base}]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf {base} (j.val+1)) (pf {base} j.val) (idsC[{base}]!))=true) ∧
   mulOK (tid[{base}]!) (idsB[{base}]!) (pf {base} 11)=true ∧ addOK (wid[{base}+1]!) (wid[{base}]!) (tid[{base}]!)=true ∧
   sf {base} 0=zeroId ∧ sf {base} 17=idsC[{base}]! ∧ pf {base} 0=oneId := by decide +kernel
end ERKPhysical
''')
xs=['import '+n for n in ps]+['namespace ERKPhysical','set_option maxHeartbeats 0','set_option maxRecDepth 50000','''theorem graphRows (i : Nat) (hi : i<17) :
    (List.finRange 17).all (fun j=>addOK (sf i (j.val+1)) (sf i j.val) (af i j.val))=true ∧
    (idsB[i]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf i (j.val+1)) (pf i j.val) (idsC[i]!))=true) ∧
    mulOK (tid[i]!) (idsB[i]!) (pf i 11)=true ∧ addOK (wid[i+1]!) (wid[i]!) (tid[i]!)=true ∧
    sf i 0=zeroId ∧ sf i 17=idsC[i]! ∧ pf i 0=oneId := by''']
for i in range(16):xs +=[f'  by_cases h{i} : i={i}',f'  · subst i;exact row_{i}']
xs+=['  have h : i=16 := by omega','  subst i;exact row_16','''theorem finalGates : wid[0]!=zeroId ∧ mulOK scaledId twelveId (wid[17]!)=true ∧ addOK idBush scaledId minusId=true := by decide +kernel
#print axioms graphRows
end ERKPhysical'''.replace('wid[0]!=zeroId','wid[0]! = zeroId')];write_generated((DIR/'BindGraph.lean'), '\n'.join(xs)+'\n')
print('certificates for every 17x17 actual clock prefix, 17x11 powers, physical b-weighted sum and final subtraction.')
