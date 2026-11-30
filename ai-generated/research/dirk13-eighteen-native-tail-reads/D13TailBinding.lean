module

public import D13FifthAlgebra
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail
open D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def p1At (K eta Y : ℝ) := pAt K Y+eta*mAt K Y
def p2At (K eta V Y : ℝ) := Y*pAt K Y+eta*V*mAt K Y
def jp1At (K eta Y : ℝ) := pJ K Y+eta*mJ K Y
def jp2At (K eta V Y : ℝ) := xpJ K Y+eta*V*mJ K Y
def tp1At (K eta Y : ℝ) := pT K Y+eta*mT K Y
def tp2At (K eta V Y : ℝ) := xpT K Y+eta*V*mT K Y
def m6At (K V Y : ℝ) := (Y-V)*mAt K Y
def gapD (K eta V Y : ℝ) := jp2At K eta V Y-Y*jp1At K eta Y
def gapE (K eta V Y : ℝ) :=
  tp2At K eta V Y-Y*tp1At K eta Y+(Y-1)*kappa+Y*QAt K Y-RAt K Y
def gapB (K eta Y : ℝ) := tp1At K eta Y-kappa-QAt K Y

private theorem minus_root {A B C U : ℝ} (A0 : A≠0) (dd : 0≤B^2-4*A*C)
    (root : U=(-B-Real.sqrt (B^2-4*A*C))/(2*A)) : A*U^2+B*U+C=0 := by
  have q : 2*A*U+B= -Real.sqrt (B^2-4*A*C) := by
    rw [root]
    field_simp [A0] <;> ring
  have z : (2*A*U+B)^2=B^2-4*A*C := by rw [q,neg_sq,Real.sq_sqrt dd]
  have r : (4*A)*(A*U^2+B*U+C)=0 := by linear_combination z
  exact (mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) A0)

theorem selected_k_zero (x : V8) (S : SelectedRoot x) : kRoot (k x)=0 := by
  exact minus_root (A:=22702080000) (B:=44209625600) (C:=199463751)
    (by norm_num) (by norm_num) S.selectedK

theorem selected_v_zero (x : V8) (S : SelectedRoot x) : vRoot (k x) (v x)=0 := by
  have aa : qa (k x)< -10 := by unfold qa; linarith only [(bound_k x S.inBox).2]
  have bb : qb (k x)<12 := by unfold qb; linarith only [(bound_k x S.inBox).1]
  have dd : 0≤qa (k x)^2-4*(1:ℝ)*qb (k x) := by
    nlinarith only [aa,bb,sq_nonneg (qa (k x)+10)]
  apply (show (1:ℝ)*(v x)^2+qa (k x)*v x+qb (k x)=0 → vRoot (k x) (v x)=0 from
    fun e=>by simpa only [vRoot,one_mul] using e)
  apply minus_root one_ne_zero dd
  simpa only [mul_one] using S.selectedV

theorem selected_h_zero (x : V8) (S : SelectedRoot x) :
    headLead x*(h x)^2+headLinear x*h x+headConst x=0 :=
  minus_root S.leadPos.ne' S.sixthDisc.le S.selectedH

theorem lit_AA114 (x : V8) : lit114 x=AA (k x) (v x) := by
  norm_num [AA,lit114,lit113,lit112,lit111,lit110,lit109,lit92,lit91,lit90,lit89,lit88,lit87,lit86,lit85,lit84,lit83,lit82,lit81,lit80,lit79,lit78,lit77,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_II123 (x : V8) : lit123 x=II (k x) (v x) := by
  norm_num [II,lit123,lit122,lit121,lit120,lit119,lit118,lit117,lit116,lit115,lit108,lit107,lit106,lit105,lit104,lit103,lit102,lit101,lit100,lit99,lit98,lit97,lit96,lit95,lit94,lit93,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_mAt134 (x : V8) : lit134 x=mAt (k x) (v x) := by
  norm_num [mAt,lit134,lit133,lit132,lit131,lit130,lit129,lit128,lit127,lit40,lit39,lit38,lit37,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_pAt141 (x : V8) : lit141 x=pAt (k x) (v x) := by
  norm_num [pAt,lit141,lit140,lit139,lit138,lit137,lit136,lit135,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,lit28,lit27,lit26,lit25,lit24,lit23,lit22,lit21,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_p1At277 (x : V8) : lit277 x=p1At (k x) (fifthSlope x) (w x) := by
  norm_num [p1At,pAt,mAt,fifthSlope,lit277,lit276,lit275,lit274,lit273,lit272,lit271,lit270,lit269,lit153,lit152,lit151,lit150,lit149,lit148,lit147,lit146,lit40,lit39,lit38,lit37,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,lit28,lit27,lit26,lit25,lit24,lit23,lit22,lit21,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_jp1At287 (x : V8) : lit287 x=jp1At (k x) (fifthSlope x) (w x) := by
  norm_num [jp1At,pJ,mJ,fifthSlope,lit287,lit286,lit285,lit284,lit283,lit282,lit281,lit280,lit279,lit278,lit186,lit185,lit183,lit182,lit180,lit179,lit177,lit176,lit174,lit173,lit153,lit152,lit151,lit150,lit149,lit148,lit147,lit146,lit40,lit39,lit38,lit37,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,lit28,lit27,lit26,lit25,lit24,lit23,lit22,lit21,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_m6At303 (x : V8) : lit303 x=m6At (k x) (v x) (w x) := by
  norm_num [m6At,mAt,lit303,lit302,lit301,lit300,lit299,lit298,lit297,lit296,lit295,lit294,lit171,lit170,lit169,lit168,lit167,lit166,lit165,lit164,lit163,lit40,lit39,lit38,lit37,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_gapD268 (x : V8) : lit268 x=gapD (k x) (fifthSlope x) (v x) (w x) := by
  norm_num [gapD,jp2At,jp1At,pJ,mJ,xpJ,fifthSlope,lit268,lit267,lit266,lit265,lit264,lit263,lit262,lit261,lit260,lit259,lit258,lit257,lit201,lit200,lit199,lit198,lit197,lit196,lit195,lit194,lit193,lit192,lit191,lit190,lit189,lit188,lit187,lit186,lit185,lit183,lit182,lit180,lit179,lit177,lit176,lit174,lit173,lit162,lit161,lit160,lit159,lit158,lit157,lit156,lit155,lit154,lit153,lit152,lit151,lit150,lit149,lit148,lit147,lit146,lit40,lit39,lit38,lit37,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,lit28,lit27,lit26,lit25,lit24,lit23,lit22,lit21,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_gapE256 (x : V8) : lit256 x=gapE (k x) (fifthSlope x) (v x) (w x) := by
  norm_num [gapE,tp1At,tp2At,pT,mT,xpT,kappa,QAt,RAt,fifthSlope,lit256,lit255,lit254,lit253,lit252,lit251,lit250,lit249,lit248,lit247,lit246,lit245,lit244,lit243,lit242,lit241,lit240,lit239,lit238,lit237,lit236,lit235,lit234,lit233,lit232,lit231,lit230,lit229,lit228,lit227,lit226,lit225,lit224,lit223,lit222,lit221,lit220,lit219,lit213,lit212,lit211,lit210,lit209,lit208,lit207,lit206,lit205,lit204,lit203,lit202,lit192,lit162,lit161,lit160,lit158,lit157,lit154,lit153,lit152,lit149,lit148,lit76,lit75,lit74,lit73,lit72,lit71,lit70,lit69,lit68,lit67,lit66,lit65,lit64,lit63,lit62,lit61,lit60,lit59,lit58,lit57,lit56,lit55,lit54,lit53,lit52,lit51,lit50,lit49,lit48,lit47,lit46,lit45,lit44,lit43,lit42,lit41,lit40,lit39,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,lit28,lit27,lit26,lit25,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem lit_gapB293 (x : V8) : lit293 x=gapB (k x) (fifthSlope x) (w x) := by
  norm_num [gapB,tp1At,pT,mT,kappa,QAt,fifthSlope,lit293,lit292,lit291,lit290,lit289,lit288,lit218,lit217,lit216,lit215,lit214,lit213,lit212,lit211,lit210,lit209,lit208,lit207,lit206,lit205,lit204,lit203,lit202,lit153,lit152,lit149,lit148,lit60,lit59,lit58,lit57,lit56,lit55,lit54,lit53,lit52,lit51,lit50,lit49,lit48,lit47,lit46,lit45,lit42,lit41,lit40,lit39,lit36,lit35,lit34,lit33,lit32,lit31,lit30,lit29,k,v,h,w,s,lit0,lit1,lit2,lit3,lit4] <;> ring

theorem literal_fifth_amp (x : V8) : fifthAmp x= -II (k x) (v x) / AA (k x) (v x) := by
  unfold fifthAmp lit126 lit124 lit125
  rw [lit_II123,lit_AA114,div_eq_mul_inv]

theorem literal_fifth_slope (x : V8) :
    fifthSlope x=(fifthAmp x-pAt (k x) (v x))/mAt (k x) (v x) := by
  unfold fifthSlope
  unfold lit145 lit143 lit144
  unfold lit142
  rw [lit_pAt141,lit_mAt134]
  simp [fifthAmp,sub_eq_add_neg,div_eq_mul_inv]

theorem literal_fifth_guard (x : V8) (hx : InRootBox x) : AA (k x) (v x)≠0 := by
  have e := baseRange x hx 114 (by decide)
  rw [reflect114] at e
  rw [lit_AA114] at e
  exact (boxStrictPos (by decide +kernel) e).ne'

theorem literal_fifth_hull (x : V8) (hx : InRootBox x) : mAt (k x) (v x)≠0 := by
  have e := baseRange x hx 134 (by decide)
  rw [reflect134,lit_mAt134] at e
  exact (boxStrictPos (by decide +kernel) e).ne'

theorem literal_sixth_hull (x : V8) (hx : InRootBox x) : m6At (k x) (v x) (w x)≠0 := by
  have e := baseRange x hx 303 (by decide)
  rw [reflect303,lit_m6At303] at e
  exact (boxStrictNeg (by decide +kernel) e).ne

theorem selected_fifth_paid (x : V8) (S : SelectedRoot x) :
    pJ (k x) (v x)+fifthSlope x*mJ (k x) (v x)+
      fifthAmp x*(LAt (k x) (v x)+fifthSlope x*mT (k x) (v x))=0 ∧
    II (k x) (v x)+fifthAmp x*AA (k x) (v x)=0 :=
  fifth_paid _ _ _ _ (selected_k_zero x S) (selected_v_zero x S)
    (literal_fifth_guard x S.inBox) (literal_fifth_hull x S.inBox)
    (literal_fifth_amp x) (literal_fifth_slope x)

theorem selected_sixth_shift (x : V8) (S : SelectedRoot x) :
    0<h x-p1At (k x) (fifthSlope x) (w x) := by
  simpa only [secondShift,lit_p1At277] using actual_shift_denom x S.inBox

/-- The sixth-proper normalized quadratic pays the remaining YH read
after the eight ordinary and H taps, with no numerical premise. -/
theorem selected_sixth_paid (x : V8) (S : SelectedRoot x) :
    (h x-p1At (k x) (fifthSlope x) (w x))*
      (gapD (k x) (fifthSlope x) (v x) (w x)+h x*gapE (k x) (fifthSlope x) (v x) (w x)) -
      fifthSlope x*m6At (k x) (v x) (w x)*
        (jp1At (k x) (fifthSlope x) (w x)+h x*gapB (k x) (fifthSlope x) (w x))=0 := by
  have e := selected_h_zero x S
  simp only [headLead,headLinear,headConst,
    lit316,lit315,lit314,lit313,lit312,lit311,lit310,lit309,lit308,lit307,lit306,lit305,lit304,
    lit_gapE256,lit_gapD268,lit_p1At277,lit_jp1At287,lit_gapB293,lit_m6At303] at e
  simp only [fifthSlope] at e ⊢
  linear_combination e

#print axioms selected_fifth_paid
#print axioms selected_sixth_paid
#print axioms literal_sixth_hull

end
end RKResearch.Certified.Graded.DIRK13Tail
