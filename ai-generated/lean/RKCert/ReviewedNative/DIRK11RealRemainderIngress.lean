module

public import RKCert.ReviewedNative.DIRK11RealPivotIngress
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace RKResearch.Certified.Graded.DualMoment11.FourSample
open RealInterval.IntegerTrace
open Polynomial
open scoped Polynomial
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

noncomputable def remReg478 (_ : Contact.Inputs) : ℝ := ((1:ℤ):ℝ)/((6:ℤ):ℝ)
noncomputable def remReg620 (x : Contact.Inputs) : ℝ := Contact.v83 x*Contact.v91 x
noncomputable def remReg621 (x : Contact.Inputs) : ℝ := Contact.v2 x*Contact.v354 x
noncomputable def remReg622 (x : Contact.Inputs) : ℝ := Contact.v256 x*remReg620 x
noncomputable def remReg623 (x : Contact.Inputs) : ℝ := Contact.v259 x*remReg620 x
noncomputable def remReg624 (x : Contact.Inputs) : ℝ := Contact.v262 x*remReg620 x
noncomputable def remReg625 (x : Contact.Inputs) : ℝ := Contact.v253 x*remReg620 x
noncomputable def remReg626 (x : Contact.Inputs) : ℝ := Contact.v256 x*remReg621 x
noncomputable def remReg627 (x : Contact.Inputs) : ℝ := remReg623 x+remReg626 x
noncomputable def remReg628 (x : Contact.Inputs) : ℝ := Contact.v259 x*remReg621 x
noncomputable def remReg629 (x : Contact.Inputs) : ℝ := remReg624 x+remReg628 x
noncomputable def remReg630 (x : Contact.Inputs) : ℝ := Contact.v262 x*remReg621 x
noncomputable def remReg631 (x : Contact.Inputs) : ℝ := remReg625 x+remReg630 x
noncomputable def remReg632 (x : Contact.Inputs) : ℝ := Contact.v253 x*remReg621 x
noncomputable def remReg633 (x : Contact.Inputs) : ℝ := Contact.v256 x*remReg478 x
noncomputable def remReg634 (x : Contact.Inputs) : ℝ := remReg629 x+remReg633 x
noncomputable def remReg635 (x : Contact.Inputs) : ℝ := Contact.v259 x*remReg478 x
noncomputable def remReg636 (x : Contact.Inputs) : ℝ := remReg631 x+remReg635 x
noncomputable def remReg637 (x : Contact.Inputs) : ℝ := Contact.v262 x*remReg478 x
noncomputable def remReg638 (x : Contact.Inputs) : ℝ := remReg632 x+remReg637 x
noncomputable def remReg639 (x : Contact.Inputs) : ℝ := Contact.v253 x*remReg478 x
noncomputable def remReg640 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg639 x
noncomputable def remReg641 (x : Contact.Inputs) : ℝ := -(remReg640 x)
noncomputable def remReg642 (x : Contact.Inputs) : ℝ := remReg627 x+remReg641 x
noncomputable def remReg643 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg639 x
noncomputable def remReg644 (x : Contact.Inputs) : ℝ := -(remReg643 x)
noncomputable def remReg645 (x : Contact.Inputs) : ℝ := remReg634 x+remReg644 x
noncomputable def remReg646 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg639 x
noncomputable def remReg647 (x : Contact.Inputs) : ℝ := -(remReg646 x)
noncomputable def remReg648 (x : Contact.Inputs) : ℝ := remReg636 x+remReg647 x
noncomputable def remReg649 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg639 x
noncomputable def remReg650 (x : Contact.Inputs) : ℝ := -(remReg649 x)
noncomputable def remReg651 (x : Contact.Inputs) : ℝ := remReg638 x+remReg650 x
noncomputable def remReg652 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg651 x
noncomputable def remReg653 (x : Contact.Inputs) : ℝ := -(remReg652 x)
noncomputable def remReg654 (x : Contact.Inputs) : ℝ := remReg622 x+remReg653 x
noncomputable def remReg655 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg651 x
noncomputable def remReg656 (x : Contact.Inputs) : ℝ := -(remReg655 x)
noncomputable def remReg657 (x : Contact.Inputs) : ℝ := remReg642 x+remReg656 x
noncomputable def remReg658 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg651 x
noncomputable def remReg659 (x : Contact.Inputs) : ℝ := -(remReg658 x)
noncomputable def remReg660 (x : Contact.Inputs) : ℝ := remReg645 x+remReg659 x
noncomputable def remReg661 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg651 x
noncomputable def remReg662 (x : Contact.Inputs) : ℝ := -(remReg661 x)
noncomputable def remReg663 (x : Contact.Inputs) : ℝ := remReg648 x+remReg662 x
noncomputable def remReg664 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg663 x
noncomputable def remReg665 (x : Contact.Inputs) : ℝ := -(remReg664 x)
noncomputable def remReg666 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg663 x
noncomputable def remReg667 (x : Contact.Inputs) : ℝ := -(remReg666 x)
noncomputable def remReg668 (x : Contact.Inputs) : ℝ := remReg654 x+remReg667 x
noncomputable def remReg669 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg663 x
noncomputable def remReg670 (x : Contact.Inputs) : ℝ := -(remReg669 x)
noncomputable def remReg671 (x : Contact.Inputs) : ℝ := remReg657 x+remReg670 x
noncomputable def remReg672 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg663 x
noncomputable def remReg673 (x : Contact.Inputs) : ℝ := -(remReg672 x)
noncomputable def remReg674 (x : Contact.Inputs) : ℝ := remReg660 x+remReg673 x
noncomputable def remReg675 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg674 x
noncomputable def remReg676 (x : Contact.Inputs) : ℝ := -(remReg675 x)
noncomputable def remReg677 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg674 x
noncomputable def remReg678 (x : Contact.Inputs) : ℝ := -(remReg677 x)
noncomputable def remReg679 (x : Contact.Inputs) : ℝ := remReg665 x+remReg678 x
noncomputable def remReg680 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg674 x
noncomputable def remReg681 (x : Contact.Inputs) : ℝ := -(remReg680 x)
noncomputable def remReg682 (x : Contact.Inputs) : ℝ := remReg668 x+remReg681 x
noncomputable def remReg683 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg674 x
noncomputable def remReg684 (x : Contact.Inputs) : ℝ := -(remReg683 x)
noncomputable def remReg685 (x : Contact.Inputs) : ℝ := remReg671 x+remReg684 x
noncomputable def remReg686 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg685 x
noncomputable def remReg687 (x : Contact.Inputs) : ℝ := -(remReg686 x)
noncomputable def remReg688 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg685 x
noncomputable def remReg689 (x : Contact.Inputs) : ℝ := -(remReg688 x)
noncomputable def remReg690 (x : Contact.Inputs) : ℝ := remReg676 x+remReg689 x
noncomputable def remReg691 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg685 x
noncomputable def remReg692 (x : Contact.Inputs) : ℝ := -(remReg691 x)
noncomputable def remReg693 (x : Contact.Inputs) : ℝ := remReg679 x+remReg692 x
noncomputable def remReg694 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg685 x
noncomputable def remReg695 (x : Contact.Inputs) : ℝ := -(remReg694 x)
noncomputable def remReg696 (x : Contact.Inputs) : ℝ := remReg682 x+remReg695 x
noncomputable def remReg697 (x : Contact.Inputs) : ℝ := Contact.v144 x*remReg696 x
noncomputable def remReg698 (x : Contact.Inputs) : ℝ := -(remReg697 x)
noncomputable def remReg699 (x : Contact.Inputs) : ℝ := Contact.v147 x*remReg696 x
noncomputable def remReg700 (x : Contact.Inputs) : ℝ := -(remReg699 x)
noncomputable def remReg701 (x : Contact.Inputs) : ℝ := remReg687 x+remReg700 x
noncomputable def remReg702 (x : Contact.Inputs) : ℝ := Contact.v148 x*remReg696 x
noncomputable def remReg703 (x : Contact.Inputs) : ℝ := -(remReg702 x)
noncomputable def remReg704 (x : Contact.Inputs) : ℝ := remReg690 x+remReg703 x
noncomputable def remReg705 (x : Contact.Inputs) : ℝ := Contact.v149 x*remReg696 x
noncomputable def remReg706 (x : Contact.Inputs) : ℝ := -(remReg705 x)
noncomputable def remReg707 (x : Contact.Inputs) : ℝ := remReg693 x+remReg706 x
noncomputable def modulus (x : Contact.Inputs) : ℝ[X] := C (Contact.v144 x)+C (Contact.v147 x)*X+C (Contact.v148 x)*X^2+C (Contact.v149 x)*X^3+C (Contact.v15 x)*X^4
noncomputable def polyIn0 (x : Contact.Inputs) : ℝ[X] := C (Contact.v134 x)+C (Contact.v137 x)*X+C (Contact.v138 x)*X^2+C (Contact.v139 x)*X^3
noncomputable def polyOut0 (x : Contact.Inputs) : ℝ[X] := C (Contact.v134 x)+C (Contact.v137 x)*X+C (Contact.v138 x)*X^2+C (Contact.v139 x)*X^3
noncomputable def quotient0 (x : Contact.Inputs) : ℝ[X] := (0:ℝ[X])
theorem reduction0 (x : Contact.Inputs) (u : ℝ) :
    (polyIn0 x).eval u=(polyOut0 x).eval u+(quotient0 x).eval u*(modulus x).eval u := by
  simp only [polyIn0, polyOut0, quotient0, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, Contact.v15]
  norm_num <;> ring <;> simp

theorem sample0 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn0 x).eval u=(polyOut0 x).eval u := by
  rw [reduction0,h,mul_zero,add_zero]

noncomputable def polyIn1 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (Contact.v134 x)*X+C (Contact.v137 x)*X^2+C (Contact.v138 x)*X^3+C (Contact.v139 x)*X^4
noncomputable def polyOut1 (x : Contact.Inputs) : ℝ[X] := C (Contact.v151 x)+C (Contact.v154 x)*X+C (Contact.v157 x)*X^2+C (Contact.v160 x)*X^3
noncomputable def quotient1 (x : Contact.Inputs) : ℝ[X] := C (Contact.v139 x)
theorem reduction1 (x : Contact.Inputs) (u : ℝ) :
    (polyIn1 x).eval u=(polyOut1 x).eval u+(quotient1 x).eval u*(modulus x).eval u := by
  simp only [polyIn1, polyOut1, quotient1, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v150, Contact.v151, Contact.v152, Contact.v153, Contact.v154, Contact.v155, Contact.v156, Contact.v157, Contact.v158, Contact.v159, Contact.v160]
  norm_num <;> ring <;> simp

theorem sample1 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn1 x).eval u=(polyOut1 x).eval u := by
  rw [reduction1,h,mul_zero,add_zero]

noncomputable def polyIn2 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (Contact.v134 x)*X^2+C (Contact.v137 x)*X^3+C (Contact.v138 x)*X^4+C (Contact.v139 x)*X^5
noncomputable def polyOut2 (x : Contact.Inputs) : ℝ[X] := C (Contact.v162 x)+C (Contact.v165 x)*X+C (Contact.v168 x)*X^2+C (Contact.v171 x)*X^3
noncomputable def quotient2 (x : Contact.Inputs) : ℝ[X] := C (Contact.v160 x)+C (Contact.v139 x)*X
theorem reduction2 (x : Contact.Inputs) (u : ℝ) :
    (polyIn2 x).eval u=(polyOut2 x).eval u+(quotient2 x).eval u*(modulus x).eval u := by
  simp only [polyIn2, polyOut2, quotient2, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v150, Contact.v151, Contact.v152, Contact.v153, Contact.v154, Contact.v155, Contact.v156, Contact.v157, Contact.v158, Contact.v159, Contact.v160, Contact.v161, Contact.v162, Contact.v163, Contact.v164, Contact.v165, Contact.v166, Contact.v167, Contact.v168, Contact.v169, Contact.v170, Contact.v171]
  norm_num <;> ring <;> simp

theorem sample2 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn2 x).eval u=(polyOut2 x).eval u := by
  rw [reduction2,h,mul_zero,add_zero]

noncomputable def polyIn3 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (extra4 x)*X^2+C (Contact.v134 x)*X^3+C (Contact.v137 x)*X^4+C (Contact.v138 x)*X^5+C (Contact.v139 x)*X^6
noncomputable def polyOut3 (x : Contact.Inputs) : ℝ[X] := C (Contact.v173 x)+C (Contact.v176 x)*X+C (Contact.v179 x)*X^2+C (Contact.v182 x)*X^3
noncomputable def quotient3 (x : Contact.Inputs) : ℝ[X] := C (Contact.v171 x)+C (Contact.v160 x)*X+C (Contact.v139 x)*X^2
theorem reduction3 (x : Contact.Inputs) (u : ℝ) :
    (polyIn3 x).eval u=(polyOut3 x).eval u+(quotient3 x).eval u*(modulus x).eval u := by
  simp only [polyIn3, polyOut3, quotient3, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v150, Contact.v151, Contact.v152, Contact.v153, Contact.v154, Contact.v155, Contact.v156, Contact.v157, Contact.v158, Contact.v159, Contact.v160, Contact.v161, Contact.v162, Contact.v163, Contact.v164, Contact.v165, Contact.v166, Contact.v167, Contact.v168, Contact.v169, Contact.v170, Contact.v171, Contact.v172, Contact.v173, Contact.v174, Contact.v175, Contact.v176, Contact.v177, Contact.v178, Contact.v179, Contact.v180, Contact.v181, Contact.v182]
  norm_num <;> ring <;> simp

theorem sample3 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn3 x).eval u=(polyOut3 x).eval u := by
  rw [reduction3,h,mul_zero,add_zero]

noncomputable def polyIn4 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (Contact.v256 x)*X+C (Contact.v264 x)*X^2+C (Contact.v271 x)*X^3+C (Contact.v278 x)*X^4+C (Contact.v285 x)*X^5+C (Contact.v287 x)*X^6+C (Contact.v289 x)*X^7+C (Contact.v290 x)*X^8
noncomputable def polyOut4 (x : Contact.Inputs) : ℝ[X] := C (Contact.v340 x)+C (Contact.v343 x)*X+C (Contact.v346 x)*X^2+C (Contact.v349 x)*X^3
noncomputable def quotient4 (x : Contact.Inputs) : ℝ[X] := C (Contact.v338 x)+C (Contact.v326 x)*X+C (Contact.v314 x)*X^2+C (Contact.v302 x)*X^3+C (Contact.v290 x)*X^4
theorem reduction4 (x : Contact.Inputs) (u : ℝ) :
    (polyIn4 x).eval u=(polyOut4 x).eval u+(quotient4 x).eval u*(modulus x).eval u := by
  simp only [polyIn4, polyOut4, quotient4, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v291, Contact.v292, Contact.v293, Contact.v294, Contact.v295, Contact.v296, Contact.v297, Contact.v298, Contact.v299, Contact.v300, Contact.v301, Contact.v302, Contact.v303, Contact.v304, Contact.v305, Contact.v306, Contact.v307, Contact.v308, Contact.v309, Contact.v310, Contact.v311, Contact.v312, Contact.v313, Contact.v314, Contact.v315, Contact.v316, Contact.v317, Contact.v318, Contact.v319, Contact.v320, Contact.v321, Contact.v322, Contact.v323, Contact.v324, Contact.v325, Contact.v326, Contact.v327, Contact.v328, Contact.v329, Contact.v330, Contact.v331, Contact.v332, Contact.v333, Contact.v334, Contact.v335, Contact.v336, Contact.v337, Contact.v338, Contact.v339, Contact.v340, Contact.v341, Contact.v342, Contact.v343, Contact.v344, Contact.v345, Contact.v346, Contact.v347, Contact.v348, Contact.v349]
  norm_num <;> ring <;> simp

theorem sample4 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn4 x).eval u=(polyOut4 x).eval u := by
  rw [reduction4,h,mul_zero,add_zero]

noncomputable def polyIn5 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (Contact.v365 x)*X^2+C (Contact.v370 x)*X^3+C (Contact.v377 x)*X^4+C (Contact.v384 x)*X^5+C (Contact.v391 x)*X^6+C (Contact.v393 x)*X^7+C (Contact.v395 x)*X^8+C (Contact.v396 x)*X^9
noncomputable def polyOut5 (x : Contact.Inputs) : ℝ[X] := C (Contact.v457 x)+C (Contact.v460 x)*X+C (Contact.v463 x)*X^2+C (Contact.v466 x)*X^3
noncomputable def quotient5 (x : Contact.Inputs) : ℝ[X] := C (Contact.v455 x)+C (Contact.v444 x)*X+C (Contact.v432 x)*X^2+C (Contact.v420 x)*X^3+C (Contact.v408 x)*X^4+C (Contact.v396 x)*X^5
theorem reduction5 (x : Contact.Inputs) (u : ℝ) :
    (polyIn5 x).eval u=(polyOut5 x).eval u+(quotient5 x).eval u*(modulus x).eval u := by
  simp only [polyIn5, polyOut5, quotient5, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v397, Contact.v398, Contact.v399, Contact.v400, Contact.v401, Contact.v402, Contact.v403, Contact.v404, Contact.v405, Contact.v406, Contact.v407, Contact.v408, Contact.v409, Contact.v410, Contact.v411, Contact.v412, Contact.v413, Contact.v414, Contact.v415, Contact.v416, Contact.v417, Contact.v418, Contact.v419, Contact.v420, Contact.v421, Contact.v422, Contact.v423, Contact.v424, Contact.v425, Contact.v426, Contact.v427, Contact.v428, Contact.v429, Contact.v430, Contact.v431, Contact.v432, Contact.v433, Contact.v434, Contact.v435, Contact.v436, Contact.v437, Contact.v438, Contact.v439, Contact.v440, Contact.v441, Contact.v442, Contact.v443, Contact.v444, Contact.v445, Contact.v446, Contact.v447, Contact.v448, Contact.v449, Contact.v450, Contact.v451, Contact.v452, Contact.v453, Contact.v454, Contact.v455, Contact.v456, Contact.v457, Contact.v458, Contact.v459, Contact.v460, Contact.v461, Contact.v462, Contact.v463, Contact.v464, Contact.v465, Contact.v466]
  norm_num <;> ring <;> simp

theorem sample5 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn5 x).eval u=(polyOut5 x).eval u := by
  rw [reduction5,h,mul_zero,add_zero]

noncomputable def polyIn6 (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (extra4 x)*X^2+C (extra4 x)*X^3+C (remReg622 x)*X^4+C (remReg627 x)*X^5+C (remReg634 x)*X^6+C (remReg636 x)*X^7+C (remReg638 x)*X^8+C (remReg639 x)*X^9
noncomputable def polyOut6 (x : Contact.Inputs) : ℝ[X] := C (remReg698 x)+C (remReg701 x)*X+C (remReg704 x)*X^2+C (remReg707 x)*X^3
noncomputable def quotient6 (x : Contact.Inputs) : ℝ[X] := C (remReg696 x)+C (remReg685 x)*X+C (remReg674 x)*X^2+C (remReg663 x)*X^3+C (remReg651 x)*X^4+C (remReg639 x)*X^5
theorem reduction6 (x : Contact.Inputs) (u : ℝ) :
    (polyIn6 x).eval u=(polyOut6 x).eval u+(quotient6 x).eval u*(modulus x).eval u := by
  simp only [polyIn6, polyOut6, quotient6, modulus, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, remReg640, remReg641, remReg642, remReg643, remReg644, remReg645, remReg646, remReg647, remReg648, remReg649, remReg650, remReg651, remReg652, remReg653, remReg654, remReg655, remReg656, remReg657, remReg658, remReg659, remReg660, remReg661, remReg662, remReg663, remReg664, remReg665, remReg666, remReg667, remReg668, remReg669, remReg670, remReg671, remReg672, remReg673, remReg674, remReg675, remReg676, remReg677, remReg678, remReg679, remReg680, remReg681, remReg682, remReg683, remReg684, remReg685, remReg686, remReg687, remReg688, remReg689, remReg690, remReg691, remReg692, remReg693, remReg694, remReg695, remReg696, remReg697, remReg698, remReg699, remReg700, remReg701, remReg702, remReg703, remReg704, remReg705, remReg706, remReg707]
  norm_num <;> ring <;> simp

theorem sample6 {x : Contact.Inputs} {u : ℝ} (h : (modulus x).eval u=0) :
    (polyIn6 x).eval u=(polyOut6 x).eval u := by
  rw [reduction6,h,mul_zero,add_zero]

noncomputable def inversePolynomial (x : Contact.Inputs) : ℝ[X] := C (Contact.v256 x)+C (Contact.v259 x)*X+C (Contact.v262 x)*X^2+C (Contact.v253 x)*X^3
noncomputable def hSource (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (Contact.v15 x)*X+C (Contact.v140 x)*X^2+C (Contact.v141 x)*X^3+C (Contact.v142 x)*X^4+C (Contact.v143 x)*X^5
theorem product4 (x : Contact.Inputs) (u : ℝ) :
    (polyIn4 x).eval u=(hSource x).eval u*(inversePolynomial x).eval u := by
  simp only [polyIn4, hSource, inversePolynomial, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v15, Contact.v263, Contact.v264, Contact.v265, Contact.v266, Contact.v267, Contact.v268, Contact.v269, Contact.v270, Contact.v271, Contact.v272, Contact.v273, Contact.v274, Contact.v275, Contact.v276, Contact.v277, Contact.v278, Contact.v279, Contact.v280, Contact.v281, Contact.v282, Contact.v283, Contact.v284, Contact.v285, Contact.v286, Contact.v287, Contact.v288, Contact.v289, Contact.v290]
  norm_num <;> ring <;> simp

noncomputable def deltaSource (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (Contact.v350 x)*X^2+C (Contact.v362 x)*X^3+C (Contact.v363 x)*X^4+C (Contact.v364 x)*X^5+C (Contact.v361 x)*X^6
theorem product5 (x : Contact.Inputs) (u : ℝ) :
    (polyIn5 x).eval u=(deltaSource x).eval u*(inversePolynomial x).eval u := by
  simp only [polyIn5, deltaSource, inversePolynomial, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, Contact.v361, Contact.v365, Contact.v366, Contact.v367, Contact.v368, Contact.v369, Contact.v370, Contact.v371, Contact.v372, Contact.v373, Contact.v374, Contact.v375, Contact.v376, Contact.v377, Contact.v378, Contact.v379, Contact.v380, Contact.v381, Contact.v382, Contact.v383, Contact.v384, Contact.v385, Contact.v386, Contact.v387, Contact.v388, Contact.v389, Contact.v390, Contact.v391, Contact.v392, Contact.v393, Contact.v394, Contact.v395, Contact.v396]
  norm_num <;> ring <;> simp

noncomputable def momentSource (x : Contact.Inputs) : ℝ[X] := C (extra4 x)+C (extra4 x)*X+C (extra4 x)*X^2+C (extra4 x)*X^3+C (remReg620 x)*X^4+C (remReg621 x)*X^5+C (remReg478 x)*X^6
theorem product6 (x : Contact.Inputs) (u : ℝ) :
    (polyIn6 x).eval u=(momentSource x).eval u*(inversePolynomial x).eval u := by
  simp only [polyIn6, momentSource, inversePolynomial, eval_add, eval_C, eval_mul, eval_X, eval_pow, extra4, remReg478, remReg622, remReg623, remReg624, remReg625, remReg626, remReg627, remReg628, remReg629, remReg630, remReg631, remReg632, remReg633, remReg634, remReg635, remReg636, remReg637, remReg638, remReg639]
  norm_num <;> ring <;> simp

end RKResearch.Certified.Graded.DualMoment11.FourSample
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction0
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction1
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction2
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction3
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction4
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction5
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.reduction6
