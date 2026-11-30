module

public import DonorResidualCode

@[expose] public section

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

def tape1 : Tape := ⟨12,#[#[#[681, 781]], #[#[681, 781]]],#[786],#[787]⟩
def tape2 : Tape := ⟨11,#[#[#[679, 681, 803], #[685, 687, 806]], #[#[679, 681, 803], #[685, 814, 817]], #[#[679, 681, 803], #[685, 814, 817]]],#[810, 818],#[823, 819]⟩
def tape3 : Tape := ⟨10,#[#[#[447, 679, 681, 842], #[500, 685, 687, 845], #[553, 691, 693, 848]], #[#[447, 679, 681, 842], #[500, 863, 866, 869], #[553, 873, 876, 879]], #[#[447, 679, 681, 842], #[500, 863, 866, 869], #[553, 873, 884, 887]], #[#[447, 679, 681, 842], #[500, 863, 866, 869], #[553, 873, 884, 887]]],#[859, 880, 888],#[899, 893, 889]⟩
def tape4 : Tape := ⟨9,#[#[#[434, 447, 679, 681, 914], #[487, 500, 685, 687, 917], #[540, 553, 691, 693, 920], #[710, 712, 10, 10, 923]], #[#[434, 447, 679, 681, 914], #[487, 935, 938, 941, 944], #[540, 948, 951, 954, 957], #[710, 961, 964, 967, 970]], #[#[434, 447, 679, 681, 914], #[487, 935, 938, 941, 944], #[540, 948, 975, 978, 981], #[710, 961, 985, 988, 991]], #[#[434, 447, 679, 681, 914], #[487, 935, 938, 941, 944], #[540, 948, 975, 978, 981], #[710, 961, 985, 996, 999]], #[#[434, 447, 679, 681, 914], #[487, 935, 938, 941, 944], #[540, 948, 975, 978, 981], #[710, 961, 985, 996, 999]]],#[931, 971, 992, 1000],#[1019, 1011, 1005, 1001]⟩
def tape5 : Tape := ⟨8,#[#[#[1584, 434, 447, 679, 681, 1927], #[474, 487, 500, 685, 687, 1930], #[527, 540, 553, 691, 693, 1933], #[708, 710, 712, 10, 10, 1936], #[581, 594, 607, 697, 699, 1943]], #[#[1584, 434, 447, 679, 681, 1927], #[474, 1948, 1951, 1954, 1957, 1960], #[527, 1964, 1967, 1970, 1973, 1976], #[708, 1980, 1983, 1986, 1989, 1992], #[581, 1996, 1999, 2002, 2005, 2008]], #[#[1584, 434, 447, 679, 681, 1927], #[474, 1948, 1951, 1954, 1957, 1960], #[527, 1964, 2013, 2016, 2019, 2022], #[708, 1980, 2026, 2029, 2032, 2035], #[581, 1996, 2039, 2042, 2045, 2048]], #[#[1584, 434, 447, 679, 681, 1927], #[474, 1948, 1951, 1954, 1957, 1960], #[527, 1964, 2013, 2016, 2019, 2022], #[708, 1980, 2026, 2053, 2056, 2059], #[581, 1996, 2039, 2063, 2066, 2069]], #[#[1584, 434, 447, 679, 681, 1927], #[474, 1948, 1951, 1954, 1957, 1960], #[527, 1964, 2013, 2016, 2019, 2022], #[708, 1980, 2026, 2053, 2056, 2059], #[581, 1996, 2039, 2063, 2074, 2077]], #[#[1584, 434, 447, 679, 681, 1927], #[474, 1948, 1951, 1954, 1957, 1960], #[527, 1964, 2013, 2016, 2019, 2022], #[708, 1980, 2026, 2053, 2056, 2059], #[581, 1996, 2039, 2063, 2074, 2077]]],#[1944, 2009, 2049, 2070, 2078],#[2107, 2097, 2089, 2083, 2079]⟩
def tapes : Array Tape := #[tape1,tape2,tape3,tape4,tape5]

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

theorem gate1 : initialOK tape1=true ∧ pivotOK tape1=true ∧
    forwardOK tape1=true ∧ backOK tape1=true ∧ physicalOK tape1=true := by decide +kernel
#print axioms gate1
theorem gate2 : initialOK tape2=true ∧ pivotOK tape2=true ∧
    forwardOK tape2=true ∧ backOK tape2=true ∧ physicalOK tape2=true := by decide +kernel
#print axioms gate2
theorem gate3 : initialOK tape3=true ∧ pivotOK tape3=true ∧
    forwardOK tape3=true ∧ backOK tape3=true ∧ physicalOK tape3=true := by decide +kernel
#print axioms gate3
theorem gate4 : initialOK tape4=true ∧ pivotOK tape4=true ∧
    forwardOK tape4=true ∧ backOK tape4=true ∧ physicalOK tape4=true := by decide +kernel
#print axioms gate4
theorem gate5 : initialOK tape5=true ∧ pivotOK tape5=true ∧
    forwardOK tape5=true ∧ backOK tape5=true ∧ physicalOK tape5=true := by decide +kernel
#print axioms gate5
end ERKPhysical.Donor
