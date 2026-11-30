module

public import PhysicalProgram
public import PhData00
public import PhData01
public import PhData02
public import PhData03
public import PhData04
public import PhData05
public import PhData06
public import PhData07
public import PhData08
public import PhData09
public import PhData10
public import PhData11
public import PhData12
public import PhData13
public import PhData14
public import PhData15
public import PhData16
public import PhData17
public import PhData18
public import PhData19
public import PhData20
public import PhData21
public import PhData22
public import PhData23
public import PhData24
public import PhData25
public import PhData26
public import PhData27
public import PhData28
public import PhData29
public import PhData30
public import PhData31
public import PhData32
public import PhData33
public import PhData34
public import PhData35
public import PhData36
public import PhData37
public import PhData38
public import PhData39
public import PhData40
public import PhData41
public import PhData42
public import PhData43
public import PhData44
public import PhData45
public import PhData46
public import PhData47
public import PhData48
public import PhData49
public import PhData50
public import PhData51
public import PhData52
public import PhData53
public import PhData54
public import PhData55
public import PhData56
public import PhData57
public import PhData58
public import PhData59

@[expose] public section
namespace ERKPhysical
open ERKShort
def dbox (i : Nat) : Box := match i/100 with
 | 0 => datum0 (i%100)
 | 1 => datum1 (i%100)
 | 2 => datum2 (i%100)
 | 3 => datum3 (i%100)
 | 4 => datum4 (i%100)
 | 5 => datum5 (i%100)
 | 6 => datum6 (i%100)
 | 7 => datum7 (i%100)
 | 8 => datum8 (i%100)
 | 9 => datum9 (i%100)
 | 10 => datum10 (i%100)
 | 11 => datum11 (i%100)
 | 12 => datum12 (i%100)
 | 13 => datum13 (i%100)
 | 14 => datum14 (i%100)
 | 15 => datum15 (i%100)
 | 16 => datum16 (i%100)
 | 17 => datum17 (i%100)
 | 18 => datum18 (i%100)
 | 19 => datum19 (i%100)
 | 20 => datum20 (i%100)
 | 21 => datum21 (i%100)
 | 22 => datum22 (i%100)
 | 23 => datum23 (i%100)
 | 24 => datum24 (i%100)
 | 25 => datum25 (i%100)
 | 26 => datum26 (i%100)
 | 27 => datum27 (i%100)
 | 28 => datum28 (i%100)
 | 29 => datum29 (i%100)
 | 30 => datum30 (i%100)
 | 31 => datum31 (i%100)
 | 32 => datum32 (i%100)
 | 33 => datum33 (i%100)
 | 34 => datum34 (i%100)
 | 35 => datum35 (i%100)
 | 36 => datum36 (i%100)
 | 37 => datum37 (i%100)
 | 38 => datum38 (i%100)
 | 39 => datum39 (i%100)
 | 40 => datum40 (i%100)
 | 41 => datum41 (i%100)
 | 42 => datum42 (i%100)
 | 43 => datum43 (i%100)
 | 44 => datum44 (i%100)
 | 45 => datum45 (i%100)
 | 46 => datum46 (i%100)
 | 47 => datum47 (i%100)
 | 48 => datum48 (i%100)
 | 49 => datum49 (i%100)
 | 50 => datum50 (i%100)
 | 51 => datum51 (i%100)
 | 52 => datum52 (i%100)
 | 53 => datum53 (i%100)
 | 54 => datum54 (i%100)
 | 55 => datum55 (i%100)
 | 56 => datum56 (i%100)
 | 57 => datum57 (i%100)
 | 58 => datum58 (i%100)
 | 59 => datum59 (i%100)
 | _ => ⟨0,0⟩
def qc (i l : Nat) : Int × Nat := if i<1304 then shortQ[l]! else lit[l]!
def varBox (l : Nat) : Box := let c:=shortCenter[l]!; ⟨c-(2:Nat)^70,c+(2:Nat)^70⟩
def opGuard (f l r i : Nat) : Option Box := do
  match f with
  | 0 => do
    guard (l<(if i<1304 then shortQ.size else lit.size))
    let (n,d):=qc i l;guard (0<d);pure (Box.literal n d)
  | 1 => do guard (l<8);pure (varBox l)
  | 2 => do guard (l<i && r<i);pure ((dbox l).add (dbox r))
  | 3 => do guard (l<i);pure (dbox l).neg
  | 4 => do guard (l<i && r<i);pure ((dbox l).mul (dbox r))
  | 5 => do guard (l<i);(dbox l).inv?
  | _ => none
def line (i : Nat) : Option Box :=
  let cmd:=ERKPhysical.opcode i;opGuard (cmd/(16384*16384)) (cmd/16384%16384) (cmd%16384) i
def lineOK (i : Nat) := decide (line i=some (dbox i))
def pageOK (a n : Nat) := (List.range n).all (fun j=>lineOK (a+j))
end ERKPhysical
