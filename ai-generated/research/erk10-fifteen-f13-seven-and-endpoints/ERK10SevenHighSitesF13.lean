module

public import Init

/-! Necessary and sufficient scalar degree-nine support test at seven nonzero sites. -/

@[expose] public section
namespace RKCert.ERK10SevenHighSitesF13

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def inv : Array Nat := #[0,1,7,9,10,8,11,2,5,3,4,6,12]

def hull (xs : List Nat) : Array Nat :=
  xs.foldl (fun p r =>
    ((List.range (p.size+1)).map fun i =>
      ((if i=0 then 0 else p.getD (i-1) 0) + (13-r)*p.getD i 0)%13).toArray) #[1]

def moment (p : Array Nat) (d : Nat) : Nat :=
  ((List.range p.size).foldl (fun t i => t+p.getD i 0 * inv.getD (i+d+1) 0) 0)%13

def support (n : Nat) : List Nat :=
  0::1::((List.range 11).filterMap fun i =>
    if n / 2^i % 2 = 1 then some (i+2) else none)

def candidates (start : Nat) : List (List Nat) :=
  (List.range 64).filterMap fun i =>
    let xs := support (start+i)
    if xs.length==8 &&
        (List.range (10-xs.length)).all (fun d => moment (hull xs) d == 0)
    then some xs else none

def masses (xs : List Nat) : List Nat :=
  xs.map fun r =>
    let vs := xs.filter (· != r)
    let denom := vs.foldl (fun a t => a*(13+r-t)%13) 1
    (moment (hull vs) 0 * inv.getD denom 0)%13

theorem chunk0 : candidates 0 = [] := by decide +kernel
theorem chunk1 : candidates 64 = [] := by decide +kernel
theorem chunk2 : candidates 128 = [] := by decide +kernel
theorem chunk3 : candidates 192 = [] := by decide +kernel
theorem chunk4 : candidates 256 = [] := by decide +kernel
theorem chunk5 : candidates 320 = [] := by decide +kernel
theorem chunk6 : candidates 384 = [] := by decide +kernel
theorem chunk7 : candidates 448 = [] := by decide +kernel
theorem chunk8 : candidates 512 = [] := by decide +kernel
theorem chunk9 : candidates 576 = [] := by decide +kernel
theorem chunk10 : candidates 640 = [] := by decide +kernel
theorem chunk11 : candidates 704 = [] := by decide +kernel
theorem chunk12 : candidates 768 = [[0,1,2,3,4,7,10,11],[0,1,3,4,5,7,10,11],[0,1,3,4,6,7,10,11]] := by decide +kernel
theorem chunk13 : candidates 832 = [[0,1,3,4,7,8,10,11]] := by decide +kernel
theorem chunk14 : candidates 896 = [[0,1,3,4,7,9,10,11]] := by decide +kernel
theorem chunk15 : candidates 960 = [[0,1,2,5,8,9,10,11]] := by decide +kernel
theorem chunk16 : candidates 1024 = [] := by decide +kernel
theorem chunk17 : candidates 1088 = [] := by decide +kernel
theorem chunk18 : candidates 1152 = [[0,1,3,4,5,6,9,12]] := by decide +kernel
theorem chunk19 : candidates 1216 = [] := by decide +kernel
theorem chunk20 : candidates 1280 = [] := by decide +kernel
theorem chunk21 : candidates 1344 = [] := by decide +kernel
theorem chunk22 : candidates 1408 = [] := by decide +kernel
theorem chunk23 : candidates 1472 = [] := by decide +kernel
theorem chunk24 : candidates 1536 = [] := by decide +kernel
theorem chunk25 : candidates 1600 = [[0,1,2,3,6,8,11,12]] := by decide +kernel
theorem chunk26 : candidates 1664 = [] := by decide +kernel
theorem chunk27 : candidates 1728 = [] := by decide +kernel
theorem chunk28 : candidates 1792 = [[0,1,3,4,7,10,11,12]] := by decide +kernel
theorem chunk29 : candidates 1856 = [] := by decide +kernel
theorem chunk30 : candidates 1920 = [] := by decide +kernel
theorem chunk31 : candidates 1984 = [] := by decide +kernel
theorem masses0 : masses [0,1,2,3,4,7,10,11] = [3,3,0,7,8,4,8,7] := by decide +kernel
theorem masses1 : masses [0,1,2,3,6,8,11,12] = [9,9,8,6,10,10,6,8] := by decide +kernel
theorem masses2 : masses [0,1,2,5,8,9,10,11] = [6,8,6,3,4,11,12,3] := by decide +kernel
theorem masses3 : masses [0,1,3,4,5,6,9,12] = [8,6,3,12,11,4,3,6] := by decide +kernel
theorem masses4 : masses [0,1,3,4,5,7,10,11] = [3,3,7,8,0,4,8,7] := by decide +kernel
theorem masses5 : masses [0,1,3,4,6,7,10,11] = [3,3,7,8,0,4,8,7] := by decide +kernel
theorem masses6 : masses [0,1,3,4,7,8,10,11] = [3,3,7,8,4,0,8,7] := by decide +kernel
theorem masses7 : masses [0,1,3,4,7,9,10,11] = [3,3,7,8,4,0,8,7] := by decide +kernel
theorem masses8 : masses [0,1,3,4,7,10,11,12] = [3,3,7,8,4,8,7,0] := by decide +kernel

end RKCert.ERK10SevenHighSitesF13
#print axioms RKCert.ERK10SevenHighSitesF13.chunk0
#print axioms RKCert.ERK10SevenHighSitesF13.chunk1
#print axioms RKCert.ERK10SevenHighSitesF13.chunk2
#print axioms RKCert.ERK10SevenHighSitesF13.chunk3
#print axioms RKCert.ERK10SevenHighSitesF13.chunk4
#print axioms RKCert.ERK10SevenHighSitesF13.chunk5
#print axioms RKCert.ERK10SevenHighSitesF13.chunk6
#print axioms RKCert.ERK10SevenHighSitesF13.chunk7
#print axioms RKCert.ERK10SevenHighSitesF13.chunk8
#print axioms RKCert.ERK10SevenHighSitesF13.chunk9
#print axioms RKCert.ERK10SevenHighSitesF13.chunk10
#print axioms RKCert.ERK10SevenHighSitesF13.chunk11
#print axioms RKCert.ERK10SevenHighSitesF13.chunk12
#print axioms RKCert.ERK10SevenHighSitesF13.chunk13
#print axioms RKCert.ERK10SevenHighSitesF13.chunk14
#print axioms RKCert.ERK10SevenHighSitesF13.chunk15
#print axioms RKCert.ERK10SevenHighSitesF13.chunk16
#print axioms RKCert.ERK10SevenHighSitesF13.chunk17
#print axioms RKCert.ERK10SevenHighSitesF13.chunk18
#print axioms RKCert.ERK10SevenHighSitesF13.chunk19
#print axioms RKCert.ERK10SevenHighSitesF13.chunk20
#print axioms RKCert.ERK10SevenHighSitesF13.chunk21
#print axioms RKCert.ERK10SevenHighSitesF13.chunk22
#print axioms RKCert.ERK10SevenHighSitesF13.chunk23
#print axioms RKCert.ERK10SevenHighSitesF13.chunk24
#print axioms RKCert.ERK10SevenHighSitesF13.chunk25
#print axioms RKCert.ERK10SevenHighSitesF13.chunk26
#print axioms RKCert.ERK10SevenHighSitesF13.chunk27
#print axioms RKCert.ERK10SevenHighSitesF13.chunk28
#print axioms RKCert.ERK10SevenHighSitesF13.chunk29
#print axioms RKCert.ERK10SevenHighSitesF13.chunk30
#print axioms RKCert.ERK10SevenHighSitesF13.chunk31
#print axioms RKCert.ERK10SevenHighSitesF13.masses0
#print axioms RKCert.ERK10SevenHighSitesF13.masses1
#print axioms RKCert.ERK10SevenHighSitesF13.masses2
#print axioms RKCert.ERK10SevenHighSitesF13.masses3
#print axioms RKCert.ERK10SevenHighSitesF13.masses4
#print axioms RKCert.ERK10SevenHighSitesF13.masses5
#print axioms RKCert.ERK10SevenHighSitesF13.masses6
#print axioms RKCert.ERK10SevenHighSitesF13.masses7
#print axioms RKCert.ERK10SevenHighSitesF13.masses8
