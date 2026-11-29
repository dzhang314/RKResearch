"""Produce sharded typed input and exact coefficientwise fold checks; no Lean math dependencies."""
from fractions import Fraction as Q
from math import lcm
from hashlib import sha256
from pathlib import Path
import gzip,json,sys
trace,literal,out=sys.argv[1:4]
def get(f,ds):
 with gzip.open(f,'rb') as p:d=p.read()
 assert sha256(d).hexdigest()==ds
 return json.loads(d)
T=get(trace,'29af679239def6849b8d7cd520987fc853464d44ec7df67fb0f451b7c6366cf7')
D=get(literal,'69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18')
P=Path(out);P.mkdir(parents=True,exist_ok=True)
A=T['rawA'];b=T['rawb']
assert len(A)==len(b)==29
assert all(len(r)==i for i,r in enumerate(A))
alias=dict(D['aliases']);labels=[];keep=[]
for i in range(29):
 if i not in alias:labels.append(len(keep));keep.append(i)
 else:labels.append(labels[alias[i]])
assert len(keep)==21 and all(j not in alias for i,j in alias.items())
def row(r):
 rr=[tuple(list(map(Q,p))for p in e) for e in r]
 den=lcm(*(t.denominator for ed in rr for p in ed for t in p))
 no=lambda k: f'({k})' if k<0 else str(k)
 ls=lambda p:'['+','.join(no(int(t*den))for t in p)+']'
 ep=lambda z:'('+ls(z[0])+','+ls(z[1])+')'
 return f'⟨[{",".join(map(ep,rr))}],{den}⟩'
def text(imp,s):
 return ''.join(f'import {x}\n'for x in imp)+('namespace ERK12Native.RawFold\n'
    'set_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'+s+'\nend ERK12Native.RawFold\n')
ns='def code : List Nat := '+str(labels)+'\n'
ns+='def label (i : Nat) : Nat := code[i]?.getD 0\n'
ns+='def keeps : List Nat := '+str(keep)+'\n'
ns+='def keep (i : Nat) : Nat := keeps[i]?.getD 0\n'
ns+='theorem code_bounds : (List.range 29).all (fun i=>decide (label i<21))=true := by decide +kernel\n'
ns+='theorem keep_bounds : (List.range 21).all (fun i=>decide (keep i<29))=true := by decide +kernel\n'
ns+='theorem keep_label : (List.range 21).all (fun i=>decide (label (keep i)=i))=true := by decide +kernel\n'
(P/'RawIndex.lean').write_text(text(['FoldCore'],ns))
for i,r in enumerate(A):
 old=labels[i]
 s=f'def raw{i:02} : RawRow := {row(r)}\n'
 s+=f'theorem raw{i:02}_den : 0<raw{i:02}.den := by decide +kernel\n'
 s+=f'theorem raw{i:02}_len : raw{i:02}.terms.length={i} := by decide +kernel\n'
 s+=f'''theorem raw{i:02}_match : (List.range 21).all
    (fun k => (foldedRead (List.range 29) label raw{i:02} k).eqCheck
       ⟨ERK12Native.Physical.row{old:02}.terms[k]?.getD zpair,
        ERK12Native.Physical.row{old:02}.den⟩)=true := by decide +kernel
'''
 (P/f'Raw{i:02}.lean').write_text(text(['RawIndex',f'Row{old:02}'],s))
ss='def raw : Nat→RawRow\n'+''.join(f'  | {i} => raw{i:02}\n'for i in range(29))+'  | _ => ⟨[],1⟩\n'
cases='  have hcase : '+' ∨ '.join(f'i={i}'for i in range(29))+' := by omega\n'
cases+='  rcases hcase with '+'|'.join('rfl'for _ in range(29))+'\n'
for field,typ in [('den','0<(raw i).den'),('len','(raw i).terms.length=i'),('match', '''(List.range 21).all
    (fun k => (foldedRead (List.range 29) label (raw i) k).eqCheck
       ⟨(ERK12Native.Physical.row (label i)).terms[k]?.getD zpair,
         (ERK12Native.Physical.row (label i)).den⟩)=true''')]:
 ss+=f'theorem raw_{field} (i : Nat) (h : i<29) : {typ} := by\n'+cases
 for i in range(29):
  ss+=f'  · exact raw{i:02}_{field}\n'
(P/'RawRows.lean').write_text(text(['Rows']+[f'Raw{i:02}'for i in range(29)],ss))
sm=f'def rawB : RawRow := {row(b)}\n'
sm+='theorem rawB_den : 0<rawB.den := by decide +kernel\n'
sm+='theorem rawB_len : rawB.terms.length=29 := by decide +kernel\n'
sm+='''theorem rawB_match : (List.range 21).all
    (fun k => (foldedRead (List.range 29) label rawB k).eqCheck
       ⟨ERK12Native.Physical.weights.terms[k]?.getD zpair,ERK12Native.Physical.weights.den⟩)=true := by decide +kernel
'''
(P/'RawMass.lean').write_text(text(['RawIndex','Weights'],sm))
print('29 raw row/den/alias shards, output pushforward, exact input hashes checked')
