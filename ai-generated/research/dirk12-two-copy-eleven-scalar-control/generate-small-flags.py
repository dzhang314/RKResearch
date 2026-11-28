#!/usr/bin/env python3
"""Closed RingFlagReplay data for the actual two-copy F13 tableau."""
import json
from sys import argv
from pathlib import Path
P=13; N=18
J=json.loads(Path(argv[1]).read_text())
assert J['p']==P and J['order']==12
A,b=J['A'],J['b']
assert all(len(row)==N for row in A) and len(A)==len(b)==N and all(not any(x[i+1:]) for i,x in enumerate(A))
c=[sum(row)%P for row in A]
def inner(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%P
def act(a):return [inner(w,a) for w in A]
def cw(a,b):return [x*y%P for x,y in zip(a,b,strict=True)]
def rref(V):
    B={}
    for u in V:
        v=list(u)
        for i,w in sorted(B.items()):
            if v[i]:v=[(a-v[i]*b)%P for a,b in zip(v,w,strict=True)]
        i=next((j for j,a in enumerate(v) if a),None)
        if i is None:continue
        z=pow(v[i],-1,P);v=[a*z%P for a in v]
        for k,w in list(B.items()):
            if w[i]:B[k]=[(a-w[i]*b)%P for a,b in zip(w,v,strict=True)]
        B[i]=v
    return sorted(B.items())
band=[[]]
for k in range(1,12):
    W=act([pow(q,k-1,P) for q in c])
    V=[[(k*a-pow(q,k,P))%P for a,q in zip(W,c,strict=True)]]
    V+=[act(row) for _,row in band[-1]]+[cw(c,row) for _,row in band[-1]]
    for j in range(1,k):
        V+=[cw(x,y) for _,x in band[j] for _,y in band[k-j]]
    B=rref(V); assert all(not inner(b,row) for _,row in B)
    assert all(all(v[j]==sum(v[i]*r[j] for i,r in B)%P for j in range(N)) for v in V)
    band.append(B)
assert all((i+1)*inner(b,[pow(q,i,P) for q in c])%P==1 for i in range(12))
dim=list(map(len,band)); print('flag ranks',dim)
code="""module

public import RKCert.ReviewedNative.RingFlagReplay
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace RKResearch.Certified.DIRK12TwoCopiesF13

open RingFlagReplay

abbrev K := ZMod 13
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

"""
def arr(o):
    return '#['+','.join(arr(v) for v in o)+']' if isinstance(o,list) else str(o)
for k,t,x in [('rows','Array (Array Nat)',A),('weights','Array Nat',b),('clocks','Array Nat',c),
              ('sizes','Array Nat',dim),('pivots','Array (Array Nat)',[[i for i,_ in B] for B in band]),
              ('basisRows','Array (Array (Array Nat))',[[r for _,r in B] for B in band])]:
    code+=f'def {k} : {t} := {arr(x)}\n'
code+="""
def packet : Packet 18 K where
  a i j := (rows.getD i.val #[]).getD j.val 0
  b i := weights.getD i.val 0
  clock i := clocks.getD i.val 0
  size k := sizes.getD k 0
  pivot k i := ⟨((pivots.getD k #[]).getD i.val 0)%18, Nat.mod_lt _ (by decide)⟩
  basis k i j := ((basisRows.getD k #[]).getD i.val #[]).getD j.val 0

def blockA (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkA packet d)
def blockC (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkC packet d)
def blockS (d : Nat) : Bool := (List.finRange (packet.size d)).all (checkSilent packet d)
def blockP (d e : Nat) : Bool :=
  (List.finRange (packet.size d)).all fun i =>
    (List.finRange (packet.size e)).all (checkProduct packet d e i)

end RKResearch.Certified.DIRK12TwoCopiesF13
"""
Path(argv[2]).write_text(code)
