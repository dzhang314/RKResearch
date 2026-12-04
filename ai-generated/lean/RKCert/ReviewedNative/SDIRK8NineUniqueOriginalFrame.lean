module

public import RKCert.ReviewedNative.SDIRK8NineActiveChainFrame

@[expose] public section

/-! A nine-edge original frame at width ten has no auxiliary choices:
the chronological embedding and its complete active-level profile are
both forced. Thus independently obtained frame theorems apply to the
same tableau with exactly the same operators and stage sites. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

private theorem spine_eq {N : Matrix (Fin s) (Fin s) K} {P Q : FullSpine N b 9}
    (same : P.node=Q.node) : P=Q:=by
  cases P
  cases Q
  cases same
  rfl

private theorem profile_eq {N : Matrix (Fin s) (Fin s) K} {P Q : Profile N b 9}
    (a : P.active=Q.active) (l : P.level=Q.level) : P=Q:=by
  cases P
  cases Q
  cases a
  cases l
  rfl

private theorem frame_eq {F J : Frame A b g} (sp : F.spine=J.spine) (co : F.cover=J.cover) : F=J:=by
  cases F
  cases J
  cases sp
  cases co
  rfl

theorem unique_original_frame (F J : Frame A b g) : F=J:=by
  have every (T : Frame A b g) (i : Fin s) : T.cover.active i:=by
    obtain ⟨j,rfl⟩:=T.all i
    exact (T.alone j).1
  have lv (T : Frame A b g) (i : Fin s) : T.cover.level i=i.val:=by
    obtain ⟨j,rfl⟩:=T.all i
    exact (T.alone j).2.1.trans (T.index j).symm
  refine frame_eq (spine_eq ?_) (profile_eq ?_ ?_)
  · apply DFunLike.ext
    intro i
    exact Fin.ext ((F.index i).trans (J.index i).symm)
  · funext i
    exact propext ⟨fun _=>every J i,fun _=>every F i⟩
  · funext i
    exact (lv F i).trans (lv J i).symm

end RKResearch.Certified.Graded.DepthNine.Frame
