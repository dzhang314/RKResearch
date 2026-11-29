#!/usr/bin/env python3
"""Recover the existing unswapped old physical solves, never refit."""
from pathlib import Path
from contextlib import redirect_stdout
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"erk11-seventeen-native-physical-bound"))
with redirect_stdout(sys.stderr):
    from physical_gen import *

Z,O=Q(0),Q(1)
adj=[B14[0],B14[1],B14[2],th,B14[3]]
count=[12,11,10,9,8]
phys=[0,6,7,8,9,10,11,12,13]
sp=dict(zip(phys,S+[S[-1]]))
lam={j:th[j]*(sp[j]-S[-1]) for j in phys}
beta,gamma,L,mu=cs
def tar(i,j):
    if i<3:return B14[i+1][j]-B14[i+1][-1]*th[j]
    if i==3:return beta*lam[j]+gamma*sg[j]
    return B14[4][j]-B14[4][-1]*th[j]+L*lam[j]+mu*sg[j]
def path(j):
    n=13-j
    a=[[adj[i][k]for k in range(j+1,14)]+[tar(i,j)]for i in range(n)]
    tape=[[r[:]for r in a]]
    inv=[]
    for q in range(n):
        inv.append(O/a[q][q])
        for i in range(q+1,n):
            s=a[i][q]/a[q][q]
            for k in range(q+1,n+1):a[i][k]=a[i][k]-s*a[q][k]
        tape.append([r[:]for r in a])
    out=[Z]*n
    for i in range(n-1,-1,-1):
        out[i]=(a[i][-1]-sum((a[i][k]*out[k]for k in range(i+1,n)),Z))/a[i][i]
    assert [r.i for r in out]==[A[k][j].i for k in range(j+1,14)]
    return tape,inv,out

def a1(rs):return M.arr(ix[q.i]for q in rs)
def a2(rs):return M.arr(a1(r)for r in rs)
def a3(rs):return M.arr(a2(r)for r in rs)

print("""import DonorResidualCode

namespace ERKPhysical.Donor
open Cards ClockMesh ERKShort
set_option maxRecDepth 180000
set_option maxHeartbeats 0

structure Tape where
  column : Nat
  frame : Array (Array (Array Nat))
  reciprocal : Array Nat
  solution : Array Nat
deriving Inhabited
""")
for r,j in enumerate(count,1):
    tape,i,o=path(j)
    print(f'def tape{r} : Tape := ⟨{j},{a3(tape)},{a1(i)},{a1(o)}⟩')
print("def tapes : Array Tape := #[tape1,tape2,tape3,tape4,tape5]")
print("""
def Tape.width (t : Tape) : Nat := 13-t.column
def Tape.cell (t : Tape) (k i j : Nat) : Nat := ((t.frame[k]!)[i]!)[j]!

def initialRef (t : Tape) (i j : Nat) : Ref :=
  if j=t.width then rhsRef i t.column else adjRef i (t.column+1+j)

def rawStepRef (t : Tape) (k i j : Nat) : Ref :=
  if k<i ∧ k<j then subR arRef (some (t.cell k i j))
    (arRef.mul (arRef.mul (some (t.cell k i k)) (some (t.reciprocal[k]!))) (some (t.cell k k j)))
  else some (t.cell k i j)

def backRef (t : Tape) (i : Nat) : Ref :=
  let k:=t.width
  let above:=accum arRef (some zeroAddr) ((List.range (k-(i+1))).map fun d=>
    arRef.mul (some (t.cell k i (i+1+d))) (some (t.solution[i+1+d]!)))
  arRef.mul (subR arRef (some (t.cell k i k)) above) (some (t.reciprocal[i]!))

def initialOK (t : Tape) : Bool :=
  (List.range t.width).all fun i=>
    (List.range (t.width+1)).all fun j=>decide (initialRef t i j=some (t.cell 0 i j))

def pivotOK (t : Tape) : Bool :=
  (List.range t.width).all fun k=>
    noZero (t.cell k k k) && decide
      (arRef.inv (some (t.cell k k k))=some (t.reciprocal[k]!))

def forwardOK (t : Tape) : Bool :=
  (List.range t.width).all fun k=>
    (List.range t.width).all fun i=>
      (List.range (t.width+1)).all fun j=>decide (rawStepRef t k i j=some (t.cell (k+1) i j))

def backOK (t : Tape) : Bool :=
  (List.range t.width).all fun i=>decide (backRef t i=some (t.solution[i]!))

def physicalOK (t : Tape) : Bool :=
  (List.range t.width).all fun i=>decide (t.solution[i]! = (idsA[t.column+1+i]!)[t.column]!)
""")
for r in range(1,6):
    print(f"""theorem gate{r} : initialOK tape{r}=true ∧ pivotOK tape{r}=true ∧
    forwardOK tape{r}=true ∧ backOK tape{r}=true ∧ physicalOK tape{r}=true := by decide +kernel
#print axioms gate{r}""")
print("end ERKPhysical.Donor")
