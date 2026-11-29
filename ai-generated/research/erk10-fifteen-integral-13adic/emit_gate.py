#!/usr/bin/env python3
"""Emit core Lean finite checks of the exact local coefficient ledger, not unbounded order."""
from pathlib import Path
import json
from local import read,primitive,norm,digits,evaluate,zi,flatten
here=Path(__file__).parent
D=json.loads((here/'tower.json').read_text())
tab=json.loads((here/'tableau-13pow64.json').read_text())
D={k:read(v) for k,v in D.items() if k in ('A','b','clocks','normalized_order11_bush_defect','relations') and k!='relations'} | {'rel':json.loads((here/'tower.json').read_text())['relations']}
p=13;m=13**4;f=13**3
t=primitive(read(D['rel']['R']));g=read(D['rel']['g']);a=[c[0] for c in read(D['rel']['a'])]
T=digits(t,2,p,4);G=digits([evaluate(q,T)for q in g],3,p,4);A=digits([evaluate(q,T)for q in a],7,p,4)
data=[x for row in D['A'] for x in row]+D['b']+D['clocks']+[D['normalized_order11_bush_defect']]
target=[x%p for row in tab['A'] for x in row]+[x%p for x in tab['b']+tab['c']]+[tab['bush_defect']%p]
assert len(data)==len(target)==256
out=['import Init','/-! Finite cancellation and Hensel-seed arithmetic for the rational tower. -/','namespace ERK10ThirteenAdicLocal','set_option maxRecDepth 4000','set_option maxHeartbeats 0','def evalP (c : List Nat) (v m : Nat) : Nat := c.foldr (fun x s => (x+v*s)%m) 0','def eval3 (c : List (List (List Nat))) (t d a m : Nat) : Nat := evalP (c.map (fun row => evalP (row.map (fun r => evalP r t m)) d m)) a m',f'def m : Nat := {m}',f'def t : Nat := {T}',f'def d : Nat := {G}',f'def a : Nat := {A}']
def mer(q):
 if isinstance(q,list):return [mer(x) for x in q]
 return zi(q,m)
out.append(f'example : evalP {mer(t)} t m = 0 ∧ evalP {mer([i*v for i,v in enumerate(t) if i])} t 13 = 7 := by decide +kernel')
for name,co in [('d',g),('a',a)]:
 P=mer(co);dv=mer([c if i==1 else [2*x for x in c] for i,c in enumerate(co) if i]);delta=(2*({'d':3,'a':7}[name])+zi(evaluate(co[1],T),13))%13
 out.append(f'example : evalP (({P} : List (List Nat)).map (fun s => evalP s t m)) {name} m = 0 ∧ evalP (({dv} : List (List Nat)).map (fun s => evalP s t 13)) {name} 13 = {delta} := by decide +kernel')
for k,(co,z) in enumerate(zip(data,target)):
 assert min(norm(x,p) for x in flatten(co))>=-3
 vals=[[[zi(f*x,m) for x in r]for r in row]for row in co]
 out.append(f'theorem entry{k:03} : eval3 {vals} t d a m = {f} * {z} := by decide +kernel')
out+=['example : (3*9)%13=1 := by decide +kernel','end ERK10ThirteenAdicLocal']
(here/'Integral13Local.lean').write_text('\n\n'.join(out)+'\n')
