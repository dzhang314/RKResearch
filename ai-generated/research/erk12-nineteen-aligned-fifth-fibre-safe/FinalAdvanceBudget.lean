module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FinalAdvanceBudget

theorem inputPaid (d : Nat) (hd : d ≤ 3) : 1+d ≤ 4 := by omega

theorem finalPaid : 1+3+1=5 := by decide

theorem threeSuccessors {s : Nat} (lo : 3 ≤ s) (hi : s < 4) : s=3 := by omega

theorem reverseCopyStrict {donor receiver rep : Nat}
    (hrep : rep ≤ donor) (hstrict : donor < receiver) :
    rep < receiver :=
  Nat.lt_of_le_of_lt hrep hstrict

theorem inletConstant :
    ((List.range 5).all (fun m : Nat =>
      (m+2)^2-(m+1)*(m+3)==1)) = true := by decide

end RKCert.Research.ERK12.FinalAdvanceBudget
