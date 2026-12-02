module

public import RKCert.ReviewedNative.SDIRK9GradedStructuralLow1
public import RKCert.ReviewedNative.SDIRK9GradedStructuralLow2
public import RKCert.ReviewedNative.SDIRK9GradedStructuralLow3
public import RKCert.ReviewedNative.SDIRK9GradedStructuralLow4
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid11
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid12
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid13
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid14
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid21
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid22
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid23
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid24
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid31
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid32
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid33
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid34
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid41
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid42
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid43
public import RKCert.ReviewedNative.SDIRK9GradedStructuralMid44
public import RKCert.ReviewedNative.SDIRK9GradedStructuralSrc5
public import RKCert.ReviewedNative.SDIRK9GradedStructuralSrc6
public import RKCert.ReviewedNative.SDIRK9GradedStructuralSrc7
public import RKCert.ReviewedNative.SDIRK9GradedStructuralSrc8
public import RKCert.ReviewedNative.SDIRK9GradedStructuralSrc9
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack51
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack52
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack53
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack54
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack61
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack62
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack63
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack64
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack71
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack72
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack73
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack74
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack81
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack82
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack83
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack84
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack91
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack92
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack93
public import RKCert.ReviewedNative.SDIRK9GradedStructuralBack94

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

private theorem allLow : ∀ n,LowAt (fun g => casePaid g=true) n
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralLow1
  | 2 => structuralLow2
  | 3 => structuralLow3
  | 4 => structuralLow4
  | _+5 => fun a => Fin.elim0 a

private theorem allMid : ∀ i j,MidAt (fun g => casePaid g=true) i j
  | 0,_ => fun a => Fin.elim0 a
  | _,0 => fun _ b => Fin.elim0 b
  | 1,1 => structuralMid11
  | 1,2 => structuralMid12
  | 1,3 => structuralMid13
  | 1,4 => structuralMid14
  | 2,1 => structuralMid21
  | 2,2 => structuralMid22
  | 2,3 => structuralMid23
  | 2,4 => structuralMid24
  | 3,1 => structuralMid31
  | 3,2 => structuralMid32
  | 3,3 => structuralMid33
  | 3,4 => structuralMid34
  | 4,1 => structuralMid41
  | 4,2 => structuralMid42
  | 4,3 => structuralMid43
  | 4,4 => structuralMid44
  | _+5,_ => fun a => Fin.elim0 a
  | _,_+5 => fun _ b => Fin.elim0 b

private theorem allBack5 : ∀ k,BackAt (fun g => casePaid g=true) 5 k
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralBack51
  | 2 => structuralBack52
  | 3 => structuralBack53
  | 4 => structuralBack54
  | _+5 => fun a => Fin.elim0 a

private theorem allBack6 : ∀ k,BackAt (fun g => casePaid g=true) 6 k
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralBack61
  | 2 => structuralBack62
  | 3 => structuralBack63
  | 4 => structuralBack64
  | _+5 => fun a => Fin.elim0 a

private theorem allBack7 : ∀ k,BackAt (fun g => casePaid g=true) 7 k
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralBack71
  | 2 => structuralBack72
  | 3 => structuralBack73
  | 4 => structuralBack74
  | _+5 => fun a => Fin.elim0 a

private theorem allBack8 : ∀ k,BackAt (fun g => casePaid g=true) 8 k
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralBack81
  | 2 => structuralBack82
  | 3 => structuralBack83
  | 4 => structuralBack84
  | _+5 => fun a => Fin.elim0 a

private theorem allBack9 : ∀ k,BackAt (fun g => casePaid g=true) 9 k
  | 0 => fun a => Fin.elim0 a
  | 1 => structuralBack91
  | 2 => structuralBack92
  | 3 => structuralBack93
  | 4 => structuralBack94
  | _+5 => fun a => Fin.elim0 a

private theorem allSrc : ∀ n,5≤n → n≤9 → SourceAt (fun g => casePaid g=true) n
  | 0,h,_ => by omega
  | 1,h,_ => by omega
  | 2,h,_ => by omega
  | 3,h,_ => by omega
  | 4,h,_ => by omega
  | 5,_,_ => structuralSrc5
  | 6,_,_ => structuralSrc6
  | 7,_,_ => structuralSrc7
  | 8,_,_ => structuralSrc8
  | 9,_,_ => structuralSrc9
  | n+10,_,h => by omega

private theorem allBack : ∀ n,5≤n → n≤9 → ∀ k,BackAt (fun g => casePaid g=true) n k
  | 0,h,_ => by omega
  | 1,h,_ => by omega
  | 2,h,_ => by omega
  | 3,h,_ => by omega
  | 4,h,_ => by omega
  | 5,_,_ => allBack5
  | 6,_,_ => allBack6
  | 7,_,_ => allBack7
  | 8,_,_ => allBack8
  | 9,_,_ => allBack9
  | n+10,_,h => by omega

theorem all_roles_paid : CoveredRoles (fun g => casePaid g=true) := ⟨allLow,allMid,allSrc,allBack⟩

end RKResearch.Certified.SDIRK9Graded
