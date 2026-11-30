"""Exact graph bindings for the final strict matrix row, its source, and output."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "erk11-seventeen-native-physical-bound"))
from bind_gen import *
pp=pre[-1][1][0]+[Z]
ir=lambda v:ix[v.i]
def inv(x):return O/x
ap=[ir(x)for x in pp]
ns=[];nd=[];di=[];rts=[];rss=[];rn=[];rnumer=[]
for j in range(17):
 used=ap[j]!=zid and j<16
 if used:
  nc=-c[j];den=O+nc;dv=inv(den);assert b[j].i==(pp[j]*dv).i
 else:nc=den=dv=Z
 ns.append(ir(nc));nd.append(ir(den));di.append(ir(dv))
 tot=Z;rr=[zid];tr=[]
 for i in range(16):
  v=mul(b[i],A[i][j]if j<i else Z);tr.append(ir(v));tot=add(tot,v);rr.append(ir(tot))
 rts.append(tr);rss.append(rr)
 rn.append(ir(-tot));nume=pp[j]-tot;rnumer.append(ir(nume))
 if j<16:assert mul(nume,inv(b[-1])).i==A[-1][j].i
pt=[zid];zz=Z
for v in b[:16]:zz=add(zz,v);pt.append(ir(zz))
assert add(O,-zz).i==b[-1].i
base=['import BindData','import PhGuardBase','namespace ERKPhysical']
for n,s in [('pids',ap),('negClock',ns),('denClock',nd),('denInv',di),('oldNeg',rn),('oldNum',rnumer),('bParts',pt)]:base+=['def '+n+' : Array Nat := '+M.arr(s)]
for n,s in [('oldTerm',rts),('oldSum',rss)]:base+=['def '+n+' : Array (Array Nat) := '+aan(s)]
for n,t in [('bInv',inv(b[-1])),('bNegSum',-zz)]:base+=['def '+n+' : Nat := '+str(ir(t))]
base+=['''def unaryOK (k o a : Nat) := decide (kind o=k ∧ a<o ∧ left o=a)
def negOK (o a : Nat) := unaryOK 3 o a || unaryOK 3 a o || decide ((a=zeroId ∧ o=zeroId) ∨ (a=oneId ∧ o=minusId) ∨ (a=minusId ∧ o=oneId))
def invOK (o a : Nat) := unaryOK 5 o a || decide (a=oneId ∧ o=oneId)
def noZero (a : Nat) := decide (a<nRegs ∧ ((dbox a).hi<0 ∨ 0<(dbox a).lo))
def os (j i : Nat) := (oldSum[j]!)[i]!
def ot (j i : Nat) := (oldTerm[j]!)[i]!
def sourceGate (j : Nat) : Prop :=
    (pids[j]! = zeroId ∧ idsB[j]! = zeroId) ∨
    (negOK (negClock[j]!) (idsC[j]!)=true ∧ addOK (denClock[j]!) oneId (negClock[j]!)=true ∧
     invOK (denInv[j]!) (denClock[j]!)=true ∧ noZero (denClock[j]!)=true ∧ mulOK (idsB[j]!) (pids[j]!) (denInv[j]!)=true)
def adjColumn (j : Nat) : Prop :=
    (List.finRange 16).all (fun i => mulOK (ot j i.val) (idsB[i.val]!) (af i.val j) && addOK (os j (i.val+1)) (os j i.val) (ot j i.val))=true ∧
    os j 0=zeroId ∧ negOK (oldNeg[j]!) (os j 16)=true ∧ addOK (oldNum[j]!) (pids[j]!) (oldNeg[j]!)=true ∧
    mulOK (af 16 j) (oldNum[j]!) bInv=true
instance (j : Nat) : Decidable (sourceGate j) := by unfold sourceGate;infer_instance
instance (j : Nat) : Decidable (adjColumn j) := by unfold adjColumn;infer_instance
end ERKPhysical''']
write_generated((DIR/'AdjData.lean'), '\n'.join(base)+'\n')
files=[]
for j in range(16):
 name=f'AdjColumn{j:02}';files.append(name)
 write_generated((DIR/(name+'.lean')), f'''import AdjData
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData{j} : adjColumn {j} ∧ sourceGate {j} := by decide +kernel
end ERKPhysical
''')
ls=['import '+a for a in files]+['namespace ERKPhysical','set_option maxHeartbeats 0','set_option maxRecDepth 50000','theorem adjColumns (i : Nat) (hi : i<16) : adjColumn i ∧ sourceGate i := by']
for i in range(15):ls+=[f'  by_cases h{i} : i={i}',f'  · subst i;exact adjData{i}']
ls+=['  have h : i=15 := by omega','  subst i;exact adjData15','''theorem finalWeightGates :
    invOK bInv (idsB[16]!)=true ∧ noZero (idsB[16]!)=true ∧
    negOK bNegSum (bParts[16]!)=true ∧ addOK (idsB[16]!) oneId bNegSum=true ∧
    bParts[0]! = zeroId ∧ (List.finRange 16).all (fun i=>addOK (bParts[i.val+1]!) (bParts[i.val]!) (idsB[i.val]!))=true ∧
    pids[16]! = zeroId := by decide +kernel
#print axioms adjColumns
end ERKPhysical''']
write_generated((DIR/'AdjGraph.lean'), '\n'.join(ls)+'\n')
print('Endpoint adjoint: 16 real columns, 16 scalar complement-source links, exact final mass normalization.')
