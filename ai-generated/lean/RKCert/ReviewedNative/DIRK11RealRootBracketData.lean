module

public import RKCert.ReviewedNative.DIRK11RootBrackets
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
open Polynomial
open scoped Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

structure Inputs where
  z : ℝ
  a : ℝ
  p : ℝ
  r : ℝ
  u : ℝ
  v : ℝ

def v0 (x : Inputs) := x.z
def v1 (x : Inputs) := x.a
def v2 (x : Inputs) := x.p
def v3 (x : Inputs) := x.r
def v754 (x : Inputs) := x.u
def v755 (x : Inputs) := x.v
noncomputable def v4 (_ : Inputs) : ℝ := ((0:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v5 (_ : Inputs) : ℝ := ((42:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v6 (x : Inputs) : ℝ := v0 x*v5 x
noncomputable def v7 (_ : Inputs) : ℝ := ((-84:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v8 (x : Inputs) : ℝ := v6 x+v7 x
noncomputable def v9 (x : Inputs) : ℝ := v0 x*v8 x
noncomputable def v10 (_ : Inputs) : ℝ := ((56:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v11 (x : Inputs) : ℝ := v9 x+v10 x
noncomputable def v12 (x : Inputs) : ℝ := v0 x*v11 x
noncomputable def v13 (_ : Inputs) : ℝ := ((-14:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v14 (x : Inputs) : ℝ := v12 x+v13 x
noncomputable def v15 (x : Inputs) : ℝ := v0 x*v14 x
noncomputable def v16 (_ : Inputs) : ℝ := ((1:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v17 (x : Inputs) : ℝ := v15 x+v16 x
noncomputable def v18 (_ : Inputs) : ℝ := ((132:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v19 (x : Inputs) : ℝ := v0 x*v18 x
noncomputable def v20 (_ : Inputs) : ℝ := ((-330:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v21 (x : Inputs) : ℝ := v19 x+v20 x
noncomputable def v22 (x : Inputs) : ℝ := v0 x*v21 x
noncomputable def v23 (_ : Inputs) : ℝ := ((300:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v24 (x : Inputs) : ℝ := v22 x+v23 x
noncomputable def v25 (x : Inputs) : ℝ := v0 x*v24 x
noncomputable def v26 (_ : Inputs) : ℝ := ((-120:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v27 (x : Inputs) : ℝ := v25 x+v26 x
noncomputable def v28 (x : Inputs) : ℝ := v0 x*v27 x
noncomputable def v29 (_ : Inputs) : ℝ := ((20:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v30 (x : Inputs) : ℝ := v28 x+v29 x
noncomputable def v31 (x : Inputs) : ℝ := v0 x*v30 x
noncomputable def v32 (_ : Inputs) : ℝ := ((-1:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v33 (x : Inputs) : ℝ := v31 x+v32 x
noncomputable def v37 (x : Inputs) : ℝ := v17 x*v29 x
noncomputable def v38 (x : Inputs) : ℝ := v13 x*v33 x
noncomputable def v39 (x : Inputs) : ℝ := -(v38 x)
noncomputable def v40 (x : Inputs) : ℝ := v37 x+v39 x
noncomputable def v41 (x : Inputs) : ℝ := v0 x*v40 x
noncomputable def v42 (x : Inputs) : ℝ := v0 x*v0 x
noncomputable def v43 (x : Inputs) : ℝ := v17 x*v26 x
noncomputable def v44 (x : Inputs) : ℝ := v10 x*v33 x
noncomputable def v45 (x : Inputs) : ℝ := -(v44 x)
noncomputable def v46 (x : Inputs) : ℝ := v43 x+v45 x
noncomputable def v47 (x : Inputs) : ℝ := v42 x*v46 x
noncomputable def v48 (x : Inputs) : ℝ := v0 x*v42 x
noncomputable def v49 (x : Inputs) : ℝ := v17 x*v23 x
noncomputable def v50 (x : Inputs) : ℝ := v7 x*v33 x
noncomputable def v51 (x : Inputs) : ℝ := -(v50 x)
noncomputable def v52 (x : Inputs) : ℝ := v49 x+v51 x
noncomputable def v53 (x : Inputs) : ℝ := v48 x*v52 x
noncomputable def v54 (x : Inputs) : ℝ := v42 x*v42 x
noncomputable def v55 (x : Inputs) : ℝ := v17 x*v20 x
noncomputable def v56 (x : Inputs) : ℝ := v5 x*v33 x
noncomputable def v57 (x : Inputs) : ℝ := -(v56 x)
noncomputable def v58 (x : Inputs) : ℝ := v55 x+v57 x
noncomputable def v59 (x : Inputs) : ℝ := v54 x*v58 x
noncomputable def v60 (x : Inputs) : ℝ := v0 x*v54 x
noncomputable def v61 (x : Inputs) : ℝ := v17 x*v18 x
noncomputable def v62 (x : Inputs) : ℝ := v60 x*v61 x
noncomputable def v63 (x : Inputs) : ℝ := v59 x+v62 x
noncomputable def v64 (x : Inputs) : ℝ := v53 x+v63 x
noncomputable def v65 (x : Inputs) : ℝ := v47 x+v64 x
noncomputable def v66 (x : Inputs) : ℝ := v41 x+v65 x
noncomputable def v68 (x : Inputs) : ℝ := (v62 x)⁻¹
noncomputable def v69 (x : Inputs) : ℝ := v66 x*v68 x
noncomputable def v70 (x : Inputs) : ℝ := v65 x*v68 x
noncomputable def v71 (x : Inputs) : ℝ := v64 x*v68 x
noncomputable def v72 (x : Inputs) : ℝ := v63 x*v68 x
noncomputable def v73 (x : Inputs) : ℝ := v1 x+v72 x
noncomputable def v74 (x : Inputs) : ℝ := v1 x*v73 x
noncomputable def v75 (x : Inputs) : ℝ := v71 x+v74 x
noncomputable def v76 (x : Inputs) : ℝ := v1 x*v75 x
noncomputable def v77 (x : Inputs) : ℝ := v70 x+v76 x
noncomputable def v80 (_ : Inputs) : ℝ := ((-9:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v81 (x : Inputs) : ℝ := v77 x*v80 x
noncomputable def v82 (_ : Inputs) : ℝ := ((6:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v83 (x : Inputs) : ℝ := v75 x*v82 x
noncomputable def v84 (_ : Inputs) : ℝ := ((9:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v85 (x : Inputs) : ℝ := v77 x*v84 x
noncomputable def v86 (x : Inputs) : ℝ := -(v85 x)
noncomputable def v87 (x : Inputs) : ℝ := v83 x+v86 x
noncomputable def v88 (_ : Inputs) : ℝ := ((2:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v89 (_ : Inputs) : ℝ := ((1:ℤ):ℝ)/((2:ℤ):ℝ)
noncomputable def v90 (x : Inputs) : ℝ := v87 x*v89 x
noncomputable def v91 (_ : Inputs) : ℝ := ((3:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v92 (x : Inputs) : ℝ := v73 x*v91 x
noncomputable def v93 (x : Inputs) : ℝ := -(v92 x)
noncomputable def v94 (x : Inputs) : ℝ := v75 x+v93 x
noncomputable def v95 (x : Inputs) : ℝ := -(v77 x)
noncomputable def v96 (x : Inputs) : ℝ := v94 x+v95 x
noncomputable def v97 (x : Inputs) : ℝ := v89 x*v96 x
noncomputable def v98 (x : Inputs) : ℝ := v2 x*v2 x
noncomputable def v99 (x : Inputs) : ℝ := -(v2 x)
noncomputable def v100 (x : Inputs) : ℝ := v73 x+v99 x
noncomputable def v101 (x : Inputs) : ℝ := v98 x*v100 x
noncomputable def v102 (x : Inputs) : ℝ := v2 x+v82 x
noncomputable def v103 (x : Inputs) : ℝ := v77 x*v102 x
noncomputable def v104 (x : Inputs) : ℝ := -(v103 x)
noncomputable def v105 (x : Inputs) : ℝ := v101 x+v104 x
noncomputable def v106 (_ : Inputs) : ℝ := ((12:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v107 (x : Inputs) : ℝ := v105 x*v106 x
noncomputable def v108 (x : Inputs) : ℝ := v2 x*v98 x
noncomputable def v109 (x : Inputs) : ℝ := (v107 x)⁻¹
noncomputable def v110 (x : Inputs) : ℝ := v108 x*v109 x
noncomputable def v111 (_ : Inputs) : ℝ := ((1:ℤ):ℝ)/((4:ℤ):ℝ)
noncomputable def v112 (x : Inputs) : ℝ := -(v110 x)
noncomputable def v113 (x : Inputs) : ℝ := v111 x+v112 x
noncomputable def v114 (x : Inputs) : ℝ := v2 x*v102 x
noncomputable def v115 (x : Inputs) : ℝ := v77 x*v114 x
noncomputable def v116 (x : Inputs) : ℝ := v109 x*v115 x
noncomputable def v117 (x : Inputs) : ℝ := -(v116 x)
noncomputable def v120 (_ : Inputs) : ℝ := ((-2:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v121 (x : Inputs) : ℝ := v2 x*v120 x
noncomputable def v122 (_ : Inputs) : ℝ := ((8:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v123 (x : Inputs) : ℝ := v2 x*v122 x
noncomputable def v124 (x : Inputs) : ℝ := v82 x+v123 x
noncomputable def v125 (x : Inputs) : ℝ := v117 x*v121 x
noncomputable def v126 (x : Inputs) : ℝ := v113 x*v121 x
noncomputable def v127 (x : Inputs) : ℝ := v117 x*v124 x
noncomputable def v128 (x : Inputs) : ℝ := v126 x+v127 x
noncomputable def v129 (x : Inputs) : ℝ := v113 x*v124 x
noncomputable def v130 (x : Inputs) : ℝ := v32 x*v99 x
noncomputable def v131 (x : Inputs) : ℝ := v2 x*v32 x
noncomputable def v132 (x : Inputs) : ℝ := v128 x+v130 x
noncomputable def v133 (x : Inputs) : ℝ := v129 x+v131 x
noncomputable def v134 (x : Inputs) : ℝ := v2 x*v88 x
noncomputable def v135 (x : Inputs) : ℝ := v91 x+v134 x
noncomputable def v136 (_ : Inputs) : ℝ := ((10:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v137 (x : Inputs) : ℝ := v135 x*v136 x
noncomputable def v138 (x : Inputs) : ℝ := (v137 x)⁻¹
noncomputable def v139 (x : Inputs) : ℝ := v125 x*v138 x
noncomputable def v140 (x : Inputs) : ℝ := v132 x*v138 x
noncomputable def v141 (x : Inputs) : ℝ := v133 x*v138 x
noncomputable def v142 (x : Inputs) : ℝ := v32 x+v117 x
noncomputable def v143 (x : Inputs) : ℝ := v16 x+v113 x
noncomputable def v144 (x : Inputs) : ℝ := v139 x*v142 x
noncomputable def v145 (x : Inputs) : ℝ := v139 x*v143 x
noncomputable def v146 (x : Inputs) : ℝ := v140 x*v142 x
noncomputable def v147 (x : Inputs) : ℝ := v145 x+v146 x
noncomputable def v148 (x : Inputs) : ℝ := v140 x*v143 x
noncomputable def v149 (x : Inputs) : ℝ := v141 x*v142 x
noncomputable def v150 (x : Inputs) : ℝ := v148 x+v149 x
noncomputable def v151 (x : Inputs) : ℝ := v141 x*v143 x
noncomputable def v152 (x : Inputs) : ℝ := v117 x*v117 x
noncomputable def v153 (x : Inputs) : ℝ := v113 x*v117 x
noncomputable def v154 (x : Inputs) : ℝ := v153 x+v153 x
noncomputable def v155 (x : Inputs) : ℝ := v113 x*v113 x
noncomputable def v156 (x : Inputs) : ℝ := v32 x*v152 x
noncomputable def v157 (x : Inputs) : ℝ := v32 x*v154 x
noncomputable def v158 (x : Inputs) : ℝ := v32 x*v155 x
noncomputable def v159 (x : Inputs) : ℝ := v152 x+v157 x
noncomputable def v160 (x : Inputs) : ℝ := v154 x+v158 x
noncomputable def v161 (x : Inputs) : ℝ := v32 x*v156 x
noncomputable def v162 (x : Inputs) : ℝ := v32 x*v159 x
noncomputable def v163 (x : Inputs) : ℝ := v32 x*v160 x
noncomputable def v164 (x : Inputs) : ℝ := v144 x+v161 x
noncomputable def v165 (x : Inputs) : ℝ := v147 x+v162 x
noncomputable def v166 (x : Inputs) : ℝ := v150 x+v163 x
noncomputable def v167 (x : Inputs) : ℝ := v151 x+v158 x
noncomputable def v756 (x : Inputs) : ℝ := v72 x+v754 x
noncomputable def v757 (x : Inputs) : ℝ := v754 x*v756 x
noncomputable def v758 (x : Inputs) : ℝ := v71 x+v757 x
noncomputable def v759 (x : Inputs) : ℝ := v754 x*v758 x
noncomputable def v760 (x : Inputs) : ℝ := v70 x+v759 x
noncomputable def v761 (x : Inputs) : ℝ := v754 x*v760 x
noncomputable def v762 (x : Inputs) : ℝ := v69 x+v761 x
noncomputable def v763 (x : Inputs) : ℝ := v754 x+v755 x
noncomputable def v764 (x : Inputs) : ℝ := v71 x*v763 x
noncomputable def v765 (x : Inputs) : ℝ := v70 x+v764 x
noncomputable def v766 (x : Inputs) : ℝ := v755 x*v755 x
noncomputable def v767 (x : Inputs) : ℝ := v754 x*v755 x
noncomputable def v768 (x : Inputs) : ℝ := v766 x+v767 x
noncomputable def v769 (x : Inputs) : ℝ := v754 x*v754 x
noncomputable def v770 (x : Inputs) : ℝ := v768 x+v769 x
noncomputable def v771 (x : Inputs) : ℝ := v72 x*v770 x
noncomputable def v772 (x : Inputs) : ℝ := v765 x+v771 x
noncomputable def v773 (x : Inputs) : ℝ := v755 x*v766 x
noncomputable def v774 (x : Inputs) : ℝ := v754 x*v766 x
noncomputable def v775 (x : Inputs) : ℝ := v773 x+v774 x
noncomputable def v776 (x : Inputs) : ℝ := v755 x*v769 x
noncomputable def v777 (x : Inputs) : ℝ := v775 x+v776 x
noncomputable def v778 (x : Inputs) : ℝ := v754 x*v769 x
noncomputable def v779 (x : Inputs) : ℝ := v777 x+v778 x
noncomputable def v780 (x : Inputs) : ℝ := v772 x+v779 x
noncomputable def v781 (x : Inputs) : ℝ := v97 x+v754 x
noncomputable def v782 (x : Inputs) : ℝ := v754 x*v781 x
noncomputable def v783 (x : Inputs) : ℝ := v90 x+v782 x
noncomputable def v784 (x : Inputs) : ℝ := v754 x*v783 x
noncomputable def v785 (x : Inputs) : ℝ := v81 x+v784 x
noncomputable def v786 (x : Inputs) : ℝ := v97 x*v763 x
noncomputable def v787 (x : Inputs) : ℝ := v90 x+v786 x
noncomputable def v788 (x : Inputs) : ℝ := v770 x+v787 x
noncomputable def v789 (x : Inputs) : ℝ := v167 x*v754 x
noncomputable def v790 (x : Inputs) : ℝ := v166 x+v789 x
noncomputable def v791 (x : Inputs) : ℝ := v754 x*v790 x
noncomputable def v792 (x : Inputs) : ℝ := v165 x+v791 x
noncomputable def v793 (x : Inputs) : ℝ := v754 x*v792 x
noncomputable def v794 (x : Inputs) : ℝ := v164 x+v793 x
noncomputable def v795 (x : Inputs) : ℝ := v166 x*v763 x
noncomputable def v796 (x : Inputs) : ℝ := v165 x+v795 x
noncomputable def v797 (x : Inputs) : ℝ := v167 x*v770 x
noncomputable def v798 (x : Inputs) : ℝ := v796 x+v797 x
noncomputable def Q (x : Inputs) := quartic (v69 x) (v70 x) (v71 x) (v72 x) (v16 x)
noncomputable def slopeQ (x : Inputs) := dividedDifference (v70 x) (v71 x) (v72 x) (v16 x) x.u x.v
theorem evalQ (x : Inputs) : (Q x).eval x.u=v762 x := by
  simp only [Q,quartic_eval,v16,v754,v756,v757,v758,v759,v760,v761,v762]
  norm_num <;> ring <;> simp
theorem slopeQ_eq (x : Inputs) : slopeQ x=v780 x := by
  simp only [slopeQ,dividedDifference,v16,v754,v755,v763,v764,v765,v766,v767,v768,v769,v770,v771,v772,v773,v774,v775,v776,v777,v778,v779,v780]
  norm_num <;> ring <;> simp
noncomputable def P (x : Inputs) := quartic (v81 x) (v90 x) (v97 x) (v16 x) (v4 x)
noncomputable def slopeP (x : Inputs) := dividedDifference (v90 x) (v97 x) (v16 x) (v4 x) x.u x.v
theorem evalP (x : Inputs) : (P x).eval x.u=v785 x := by
  simp only [P,quartic_eval,v4,v16,v754,v781,v782,v783,v784,v785]
  norm_num <;> ring <;> simp
theorem slopeP_eq (x : Inputs) : slopeP x=v788 x := by
  simp only [slopeP,dividedDifference,v4,v16,v754,v755,v763,v766,v767,v768,v769,v770,v786,v787,v788]
  norm_num <;> ring <;> simp
noncomputable def F (x : Inputs) := quartic (v164 x) (v165 x) (v166 x) (v167 x) (v4 x)
noncomputable def slopeF (x : Inputs) := dividedDifference (v165 x) (v166 x) (v167 x) (v4 x) x.u x.v
theorem evalF (x : Inputs) : (F x).eval x.u=v794 x := by
  simp only [F,quartic_eval,v4,v754,v789,v790,v791,v792,v793,v794]
  norm_num <;> ring <;> simp
theorem slopeF_eq (x : Inputs) : slopeF x=v798 x := by
  simp only [slopeF,dividedDifference,v4,v754,v755,v763,v766,v767,v768,v769,v770,v795,v796,v797,v798]
  norm_num <;> ring <;> simp
namespace FullQLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b37 : Box := ⟨216069185530773690655636326485659882672869681267745443284842397453381711379907273759360,216069185530773690655636326488763925000028214418212709117050440506967151188779806873700⟩
def b38 : Box := ⟨81727226720370757111612510916807698485966347023355847669056458653267277642162732172126,81727226720370757111612510922848058622674900882727724607799451041582505668940995179506⟩
def b39 : Box := ⟨-81727226720370757111612510922848058622674900882727724607799451041582505668940995179506,-81727226720370757111612510916807698485966347023355847669056458653267277642162732172126⟩
def b40 : Box := ⟨134341958810402933544023815562811824050194780385017718677042946411799205710966278579854,134341958810402933544023815571956226514061867394856861447993981853699873546617074701574⟩
def b41 : Box := ⟨60507919771864265228218049876662842112368365627899604783094707767828313703748437123989,60507919771864265228218049880788218604178476101826673098614047146532971601540709245060⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b66 : Box := ⟨4965800225083630453380922675326766185268096516111188271195538211257474925865733859247,4965800225083630453380922699133298690616709132037892757695105865365467913574793762911⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b69 : Box := ⟨18786667253257828037657233869744261559323331636125555396739591205086486751908465425253,18786667253257828037657233960089700185758519222885632186211446770035324550691310288440⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b754 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768863444640000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b756 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577813165747875578843835235287533129596948729958713391270461522331⟩
def b757 : Box := ⟨-176244465196834045158197561175901937789405826057016661316813170291875226302703914720206,-176244465196834045158197561166955972819474453173871038028011466526958781326990697675955⟩
def b758 : Box := ⟨357695250592235131730891838346121175012219583911910323251933591773032054987796536031486,357695250592235131730891838404490070896799374159747865149764580754237489740003149701016⟩
def b759 : Box := ⟨170779002730056198679849814287252623909222567935333458731487962140496210614181082968787,170779002730056198679849814315120429850505613477158755229171050652377784819492586837251⟩
def b760 : Box := ⟨-39348523785262328512566124975837421908823117821292620908339850697401275112871508853211,-39348523785262328512566124870376343149224871678088186717097807791703197272634248154225⟩
def b761 : Box := ⟨-18786667253257828037657408441940308538385466595229094428842884261355272596704660678653,-18786667253257828037657408391588681482728176812869904080665014392700758555238223171018⟩
def b762 : Box := ⟨-174572196046979062134959103539032103293056268785844796195253400,-174431498981296969657589984271894453567622665434004546912882578⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (Q x).eval x.u<0 := by
  rw [evalQ]
  exact negative_of_box (c762 h) (by decide +kernel)
end FullQLow
namespace FullQHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b37 : Box := ⟨216069185530773690655636326485659882672869681267745443284842397453381711379907273759360,216069185530773690655636326488763925000028214418212709117050440506967151188779806873700⟩
def b38 : Box := ⟨81727226720370757111612510916807698485966347023355847669056458653267277642162732172126,81727226720370757111612510922848058622674900882727724607799451041582505668940995179506⟩
def b39 : Box := ⟨-81727226720370757111612510922848058622674900882727724607799451041582505668940995179506,-81727226720370757111612510916807698485966347023355847669056458653267277642162732172126⟩
def b40 : Box := ⟨134341958810402933544023815562811824050194780385017718677042946411799205710966278579854,134341958810402933544023815571956226514061867394856861447993981853699873546617074701574⟩
def b41 : Box := ⟨60507919771864265228218049876662842112368365627899604783094707767828313703748437123989,60507919771864265228218049880788218604178476101826673098614047146532971601540709245060⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b66 : Box := ⟨4965800225083630453380922675326766185268096516111188271195538211257474925865733859247,4965800225083630453380922699133298690616709132037892757695105865365467913574793762911⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b69 : Box := ⟨18786667253257828037657233869744261559323331636125555396739591205086486751908465425253,18786667253257828037657233960089700185758519222885632186211446770035324550691310288440⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b754 : Box := ⟨47744274615695296768864044640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b756 : Box := ⟨-369142617864584784756577213184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b757 : Box := ⟨-176244465196834045158199489565961431126333752339627928227577633179483556387952892064235,-176244465196834045158199489557015466156402379456482192515264939589970193052189475257648⟩
def b758 : Box := ⟨357695250592235131730889909956061681675291657629299056341169128885423724902547558687457,357695250592235131730889910014430577559871447877136710662511107691226078014804372119323⟩
def b759 : Box := ⟨170779002730056198679851039762910511051318682204769068624810721728567749496275005104539,170779002730056198679851039790778316992601727746594769011658937307428109601252169835097⟩
def b760 : Box := ⟨-39348523785262328512564899500179534766727003551857011015017091109329736230777586717459,-39348523785262328512564899394718456007128757408652172934609921136652872490874665156379⟩
def b761 : Box := ⟨-18786667253257828037657059438619569976634745423242592526748707047614387105147850925543,-18786667253257828037657059388267942920977455640882576578146138283582652392884514962020⟩
def b762 : Box := ⟨174431124691582688586212882962869990884157472099646760614499710,174571821757264781063582003055608065308486452672157806795326420⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(Q x).eval x.u := by
  rw [evalQ]
  exact positive_of_box (c762 h) (by decide +kernel)
end FullQHigh
namespace FullQSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b754 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b763 : Box := ⟨95488549231390593537726889280000000000000000000000000000000000000000000000000000000000,95488549231390593537728089280000000000000000000000000000000000000000000000000000000000⟩
def b764 : Box := ⟨509851288377192335115614028843310410866054902471375751190737230214862115225962945071866,509851288377192335115620436167093119414207786924324645746902862575315408234648012538035⟩
def b765 : Box := ⟨299723761861873807923198089580220365048009216714749671550909417376964629498910353249868,299723761861873807923204496981596346414477301769077703800634004131234426142521177546559⟩
def b766 : Box := ⟨22795157585789262779685604022508115735598233836863447296000000000000000000000000000000,22795157585789262779686176953803504079159460201799127296000000000000000000000000000000⟩
def b767 : Box := ⟨22795157585789262779685604022508115735598233836863447296000000000000000000000000000000,22795157585789262779686176953803504079159460201799127296000000000000000000000000000000⟩
def b768 : Box := ⟨45590315171578525559371208045016231471196467673726894592000000000000000000000000000000,45590315171578525559372353907607008158318920403598254592000000000000000000000000000000⟩
def b769 : Box := ⟨22795157585789262779685604022508115735598233836863447296000000000000000000000000000000,22795157585789262779686176953803504079159460201799127296000000000000000000000000000000⟩
def b770 : Box := ⟨68385472757367788339056812067524347206794701510590341888000000000000000000000000000000,68385472757367788339058530861410512237478380605397381888000000000000000000000000000000⟩
def b771 : Box := ⟨-285090072286139078126483966897267897842388019802613837872763643973772982044585234539097,-285090072286139078126476801458034165156498442408398077035378785099012358272466669129651⟩
def b772 : Box := ⟨14633689575734729796714122682952467205621196912135833678145773403191647454325118710771,14633689575734729796727695523562181257978859360679626765255219032222067870054508416908⟩
def b773 : Box := ⟨10883382636839723830868400355879992943962535354193220043774845374021535173076536934400,10883382636839723830868810668716537150692569700222006848353178193267872336247864934400⟩
def b774 : Box := ⟨10883382636839723830868400355879992943962535354193220043774845374021535173076536934400,10883382636839723830868810668716537150692569700222006848353178193267872336247864934400⟩
def b775 : Box := ⟨21766765273679447661736800711759985887925070708386440087549690748043070346153073868800,21766765273679447661737621337433074301385139400444013696706356386535744672495729868800⟩
def b776 : Box := ⟨10883382636839723830868400355879992943962535354193220043774845374021535173076536934400,10883382636839723830868810668716537150692569700222006848353178193267872336247864934400⟩
def b777 : Box := ⟨32650147910519171492605201067639978831887606062579660131324536122064605519229610803200,32650147910519171492606432006149611452077709100666020545059534579803617008743594803200⟩
def b778 : Box := ⟨10883382636839723830868400355879992943962535354193220043774845374021535173076536934400,10883382636839723830868810668716537150692569700222006848353178193267872336247864934400⟩
def b779 : Box := ⟨43533530547358895323473601423519971775850141416772880175099381496086140692306147737600,43533530547358895323475242674866148602770278800888027393412712773071489344991459737600⟩
def b780 : Box := ⟨58167220123093625120187724106472438981471338328908713853245154899277788146631266448371,58167220123093625120202938198428329860749138161567654158667931805293557215045968154508⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c764 {x : Inputs} (h : Domain x) : b764.covers (v764 x) :=
  mul_sound (c:=b764) (c71 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c765 {x : Inputs} (h : Domain x) : b765.covers (v765 x) :=
  add_exact (c:=b765) (c70 (x:=x) h) (c764 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c771 {x : Inputs} (h : Domain x) : b771.covers (v771 x) :=
  mul_sound (c:=b771) (c72 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c772 {x : Inputs} (h : Domain x) : b772.covers (v772 x) :=
  add_exact (c:=b772) (c765 (x:=x) h) (c771 (x:=x) h) (by decide +kernel)
private theorem c773 {x : Inputs} (h : Domain x) : b773.covers (v773 x) :=
  mul_sound (c:=b773) (c755 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c774 {x : Inputs} (h : Domain x) : b774.covers (v774 x) :=
  mul_sound (c:=b774) (c754 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c775 {x : Inputs} (h : Domain x) : b775.covers (v775 x) :=
  add_exact (c:=b775) (c773 (x:=x) h) (c774 (x:=x) h) (by decide +kernel)
private theorem c776 {x : Inputs} (h : Domain x) : b776.covers (v776 x) :=
  mul_sound (c:=b776) (c755 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c777 {x : Inputs} (h : Domain x) : b777.covers (v777 x) :=
  add_exact (c:=b777) (c775 (x:=x) h) (c776 (x:=x) h) (by decide +kernel)
private theorem c778 {x : Inputs} (h : Domain x) : b778.covers (v778 x) :=
  mul_sound (c:=b778) (c754 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c779 {x : Inputs} (h : Domain x) : b779.covers (v779 x) :=
  add_exact (c:=b779) (c777 (x:=x) h) (c778 (x:=x) h) (by decide +kernel)
private theorem c780 {x : Inputs} (h : Domain x) : b780.covers (v780 x) :=
  add_exact (c:=b780) (c772 (x:=x) h) (c779 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeQ x := by
  rw [slopeQ_eq]
  exact positive_of_box (c780 h) (by decide +kernel)

section Flow
variable {X : Type*} [TopologicalSpace X] {f : X → Inputs}
  (cz : Continuous (fun q => (f q).z)) (ca : Continuous (fun q => (f q).a))
  (cp : Continuous (fun q => (f q).p)) (cr : Continuous (fun q => (f q).r))
  (cu : Continuous (fun q => (f q).u)) (cv : Continuous (fun q => (f q).v))
  (D : ∀ q, Domain (f q))
include cz ca cp cr cu cv D

private theorem d0 : Continuous (fun q => v0 (f q)) :=
  cz
private theorem d5 : Continuous (fun q => v5 (f q)) :=
  continuous_const
private theorem d6 : Continuous (fun q => v6 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d5 cz ca cp cr cu cv D)
private theorem d7 : Continuous (fun q => v7 (f q)) :=
  continuous_const
private theorem d8 : Continuous (fun q => v8 (f q)) :=
  (d6 cz ca cp cr cu cv D).add (d7 cz ca cp cr cu cv D)
private theorem d9 : Continuous (fun q => v9 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d8 cz ca cp cr cu cv D)
private theorem d10 : Continuous (fun q => v10 (f q)) :=
  continuous_const
private theorem d11 : Continuous (fun q => v11 (f q)) :=
  (d9 cz ca cp cr cu cv D).add (d10 cz ca cp cr cu cv D)
private theorem d12 : Continuous (fun q => v12 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d11 cz ca cp cr cu cv D)
private theorem d13 : Continuous (fun q => v13 (f q)) :=
  continuous_const
private theorem d14 : Continuous (fun q => v14 (f q)) :=
  (d12 cz ca cp cr cu cv D).add (d13 cz ca cp cr cu cv D)
private theorem d15 : Continuous (fun q => v15 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d14 cz ca cp cr cu cv D)
private theorem d16 : Continuous (fun q => v16 (f q)) :=
  continuous_const
private theorem d17 : Continuous (fun q => v17 (f q)) :=
  (d15 cz ca cp cr cu cv D).add (d16 cz ca cp cr cu cv D)
private theorem d18 : Continuous (fun q => v18 (f q)) :=
  continuous_const
private theorem d19 : Continuous (fun q => v19 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d20 : Continuous (fun q => v20 (f q)) :=
  continuous_const
private theorem d21 : Continuous (fun q => v21 (f q)) :=
  (d19 cz ca cp cr cu cv D).add (d20 cz ca cp cr cu cv D)
private theorem d22 : Continuous (fun q => v22 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d21 cz ca cp cr cu cv D)
private theorem d23 : Continuous (fun q => v23 (f q)) :=
  continuous_const
private theorem d24 : Continuous (fun q => v24 (f q)) :=
  (d22 cz ca cp cr cu cv D).add (d23 cz ca cp cr cu cv D)
private theorem d25 : Continuous (fun q => v25 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d24 cz ca cp cr cu cv D)
private theorem d26 : Continuous (fun q => v26 (f q)) :=
  continuous_const
private theorem d27 : Continuous (fun q => v27 (f q)) :=
  (d25 cz ca cp cr cu cv D).add (d26 cz ca cp cr cu cv D)
private theorem d28 : Continuous (fun q => v28 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d27 cz ca cp cr cu cv D)
private theorem d29 : Continuous (fun q => v29 (f q)) :=
  continuous_const
private theorem d30 : Continuous (fun q => v30 (f q)) :=
  (d28 cz ca cp cr cu cv D).add (d29 cz ca cp cr cu cv D)
private theorem d31 : Continuous (fun q => v31 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d30 cz ca cp cr cu cv D)
private theorem d32 : Continuous (fun q => v32 (f q)) :=
  continuous_const
private theorem d33 : Continuous (fun q => v33 (f q)) :=
  (d31 cz ca cp cr cu cv D).add (d32 cz ca cp cr cu cv D)
private theorem d37 : Continuous (fun q => v37 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d29 cz ca cp cr cu cv D)
private theorem d38 : Continuous (fun q => v38 (f q)) :=
  (d13 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d39 : Continuous (fun q => v39 (f q)) :=
  (d38 cz ca cp cr cu cv D).neg
private theorem d40 : Continuous (fun q => v40 (f q)) :=
  (d37 cz ca cp cr cu cv D).add (d39 cz ca cp cr cu cv D)
private theorem d41 : Continuous (fun q => v41 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d40 cz ca cp cr cu cv D)
private theorem d42 : Continuous (fun q => v42 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d0 cz ca cp cr cu cv D)
private theorem d43 : Continuous (fun q => v43 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d26 cz ca cp cr cu cv D)
private theorem d44 : Continuous (fun q => v44 (f q)) :=
  (d10 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d45 : Continuous (fun q => v45 (f q)) :=
  (d44 cz ca cp cr cu cv D).neg
private theorem d46 : Continuous (fun q => v46 (f q)) :=
  (d43 cz ca cp cr cu cv D).add (d45 cz ca cp cr cu cv D)
private theorem d47 : Continuous (fun q => v47 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d46 cz ca cp cr cu cv D)
private theorem d48 : Continuous (fun q => v48 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d49 : Continuous (fun q => v49 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d23 cz ca cp cr cu cv D)
private theorem d50 : Continuous (fun q => v50 (f q)) :=
  (d7 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d51 : Continuous (fun q => v51 (f q)) :=
  (d50 cz ca cp cr cu cv D).neg
private theorem d52 : Continuous (fun q => v52 (f q)) :=
  (d49 cz ca cp cr cu cv D).add (d51 cz ca cp cr cu cv D)
private theorem d53 : Continuous (fun q => v53 (f q)) :=
  (d48 cz ca cp cr cu cv D).mul (d52 cz ca cp cr cu cv D)
private theorem d54 : Continuous (fun q => v54 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d55 : Continuous (fun q => v55 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d20 cz ca cp cr cu cv D)
private theorem d56 : Continuous (fun q => v56 (f q)) :=
  (d5 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d57 : Continuous (fun q => v57 (f q)) :=
  (d56 cz ca cp cr cu cv D).neg
private theorem d58 : Continuous (fun q => v58 (f q)) :=
  (d55 cz ca cp cr cu cv D).add (d57 cz ca cp cr cu cv D)
private theorem d59 : Continuous (fun q => v59 (f q)) :=
  (d54 cz ca cp cr cu cv D).mul (d58 cz ca cp cr cu cv D)
private theorem d60 : Continuous (fun q => v60 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d54 cz ca cp cr cu cv D)
private theorem d61 : Continuous (fun q => v61 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d62 : Continuous (fun q => v62 (f q)) :=
  (d60 cz ca cp cr cu cv D).mul (d61 cz ca cp cr cu cv D)
private theorem d63 : Continuous (fun q => v63 (f q)) :=
  (d59 cz ca cp cr cu cv D).add (d62 cz ca cp cr cu cv D)
private theorem d64 : Continuous (fun q => v64 (f q)) :=
  (d53 cz ca cp cr cu cv D).add (d63 cz ca cp cr cu cv D)
private theorem d65 : Continuous (fun q => v65 (f q)) :=
  (d47 cz ca cp cr cu cv D).add (d64 cz ca cp cr cu cv D)
private theorem d66 : Continuous (fun q => v66 (f q)) :=
  (d41 cz ca cp cr cu cv D).add (d65 cz ca cp cr cu cv D)
private theorem d68 : Continuous (fun q => v68 (f q)) :=
  (d62 cz ca cp cr cu cv D).inv₀
      (fun q => (inv_sound (c62 (D q)) (by decide +kernel : reciprocal b62 b68)).2)
private theorem d69 : Continuous (fun q => v69 (f q)) :=
  (d66 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d70 : Continuous (fun q => v70 (f q)) :=
  (d65 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d71 : Continuous (fun q => v71 (f q)) :=
  (d64 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d72 : Continuous (fun q => v72 (f q)) :=
  (d63 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
theorem continuity : Continuous (fun q => (Q (f q)).eval (f q).u) := by
  simp only [Q,quartic_eval]
  exact (((((d69 cz ca cp cr cu cv D)).add ((d70 cz ca cp cr cu cv D).mul cu)).add ((d71 cz ca cp cr cu cv D).mul (cu.pow 2))).add ((d72 cz ca cp cr cu cv D).mul (cu.pow 3))).add ((d16 cz ca cp cr cu cv D).mul (cu.pow 4))
end Flow
end FullQSlope
namespace FullPLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613074577351345475025720273905433477576316844501385202379476162100669,354136714067360956613104641983657426217846603059937086879699284191218554915554687590088⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385337740942483925021066266670187298047014773312542349415285352124742,2146171503553410790385352749220826590411479924042494230898587484525424938440018898206096⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613104641983657426217846603059937086879699284191218554915554687590088,-354136714067360956613074577351345475025720273905433477576316844501385202379476162100669⟩
def b86 : Box := ⟨354136714067360956613074577351345475025720273905433477576316844501385202379476162100669,354136714067360956613104641983657426217846603059937086879699284191218554915554687590088⟩
def b87 : Box := ⟨2500308217620771746998412318293829400046786540575620775623331617813927551794761514225411,2500308217620771746998457391204484016629326527102431317778286768716643493355573585796184⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499206159146914700023393270287810387811665808906963775897380757112705,1250154108810385873499228695602242008314663263551215658889143384358321746677786792898092⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091,-1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993⟩
def b93 : Box := ⟨1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993,1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091⟩
def b94 : Box := ⟨1465123104185989486000621262987657614240042550150893815729959975075299865076358943254450,1465123104185989486000625564423593147300023791505458329638436595318173510636789460205107⟩
def b95 : Box := ⟨39348523785262328512563841927927275002857808211714830841812982722376133597719573566741,39348523785262328512567182442628602913094067006659676319966587132357617212839409732232⟩
def b96 : Box := ⟨1504471627971251814513185104915584889242900358362608646571772957797675998674078516821191,1504471627971251814513192746866221750213117858512118005958403182450531127849628869937339⟩
def b97 : Box := ⟨752235813985625907256592552457792444621450179181304323285886478898837999337039258410595,752235813985625907256596373433110875106558929256059002979201591225265563924814434968670⟩
def b754 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b781 : Box := ⟨563866001303127261356735673432792444621450179181304323285886478898837999337039258410595,563866001303127261356739494408110875106558929256059002979201591225265563924814434968670⟩
def b782 : Box := ⟨-1062153330434996195921951737541051437473698233289149258015604536101631926117964352600627,-1062153330434996195921944539977001465462739736972401118260553740663910884066296760978182⟩
def b783 : Box := ⟨188000778375389677577254421605863262549695036998661129796061272805331849779416404512078,188000778375389677577284155625240542851923526578814540628589643694410862611490031919910⟩
def b784 : Box := ⟨-354136714067360956612961818423374876388865203520418931403648800383567279376841526205399,-354136714067360956612905808506770915633222826768505932650754881579491255290393775217263⟩
def b785 : Box := ⟨112758927970598636855070385014546172668044117817923002634635895270,198833476886510584623776291431154228944402611727299625160912372825⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(P x).eval x.u := by
  rw [evalP]
  exact positive_of_box (c785 h) (by decide +kernel)
end FullPLow
namespace FullPHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613074577351345475025720273905433477576316844501385202379476162100669,354136714067360956613104641983657426217846603059937086879699284191218554915554687590088⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385337740942483925021066266670187298047014773312542349415285352124742,2146171503553410790385352749220826590411479924042494230898587484525424938440018898206096⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613104641983657426217846603059937086879699284191218554915554687590088,-354136714067360956613074577351345475025720273905433477576316844501385202379476162100669⟩
def b86 : Box := ⟨354136714067360956613074577351345475025720273905433477576316844501385202379476162100669,354136714067360956613104641983657426217846603059937086879699284191218554915554687590088⟩
def b87 : Box := ⟨2500308217620771746998412318293829400046786540575620775623331617813927551794761514225411,2500308217620771746998457391204484016629326527102431317778286768716643493355573585796184⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499206159146914700023393270287810387811665808906963775897380757112705,1250154108810385873499228695602242008314663263551215658889143384358321746677786792898092⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091,-1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993⟩
def b93 : Box := ⟨1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993,1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091⟩
def b94 : Box := ⟨1465123104185989486000621262987657614240042550150893815729959975075299865076358943254450,1465123104185989486000625564423593147300023791505458329638436595318173510636789460205107⟩
def b95 : Box := ⟨39348523785262328512563841927927275002857808211714830841812982722376133597719573566741,39348523785262328512567182442628602913094067006659676319966587132357617212839409732232⟩
def b96 : Box := ⟨1504471627971251814513185104915584889242900358362608646571772957797675998674078516821191,1504471627971251814513192746866221750213117858512118005958403182450531127849628869937339⟩
def b97 : Box := ⟨752235813985625907256592552457792444621450179181304323285886478898837999337039258410595,752235813985625907256596373433110875106558929256059002979201591225265563924814434968670⟩
def b754 : Box := ⟨-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b781 : Box := ⟨563866001303127261356795673432792444621450179181304323285886478898837999337039258410595,563866001303127261356799494408110875106558929256059002979201591225265563924814434968670⟩
def b782 : Box := ⟨-1062153330434996195921726439827879060304424067719919391490540600744078290716176831645892,-1062153330434996195921719242263829088293465573695756442793780870556402101472325229090843⟩
def b783 : Box := ⟨188000778375389677577479719319035639718969202567890996321125208162885485181203925466813,188000778375389677577509453338412920021197689855459216095362513801919645205461563807249⟩
def b784 : Box := ⟨-354136714067360956613273410836630402533656178642057668948425898090442212608436890941516,-354136714067360956613217400920026441778013824049094726546919891476528778337706712814026⟩
def b785 : Box := ⟨-198833485284927507935904736624191372109053589057010228960728840847,-112758936369015560167220989157639667220607285310223422152025223938⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (P x).eval x.u<0 := by
  rw [evalP]
  exact negative_of_box (c785 h) (by decide +kernel)
end FullPHigh
namespace FullPSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385337740942483925021066266670187298047014773312542349415285352124742,2146171503553410790385352749220826590411479924042494230898587484525424938440018898206096⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613104641983657426217846603059937086879699284191218554915554687590088,-354136714067360956613074577351345475025720273905433477576316844501385202379476162100669⟩
def b86 : Box := ⟨354136714067360956613074577351345475025720273905433477576316844501385202379476162100669,354136714067360956613104641983657426217846603059937086879699284191218554915554687590088⟩
def b87 : Box := ⟨2500308217620771746998412318293829400046786540575620775623331617813927551794761514225411,2500308217620771746998457391204484016629326527102431317778286768716643493355573585796184⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499206159146914700023393270287810387811665808906963775897380757112705,1250154108810385873499228695602242008314663263551215658889143384358321746677786792898092⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091,-1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993⟩
def b93 : Box := ⟨1107427853593754354269731639497243626736531505705862599388790846189876140173811384566993,1107427853593754354269733439553455382231443804165042624488672014563936020896786310504091⟩
def b94 : Box := ⟨1465123104185989486000621262987657614240042550150893815729959975075299865076358943254450,1465123104185989486000625564423593147300023791505458329638436595318173510636789460205107⟩
def b95 : Box := ⟨39348523785262328512563841927927275002857808211714830841812982722376133597719573566741,39348523785262328512567182442628602913094067006659676319966587132357617212839409732232⟩
def b96 : Box := ⟨1504471627971251814513185104915584889242900358362608646571772957797675998674078516821191,1504471627971251814513192746866221750213117858512118005958403182450531127849628869937339⟩
def b97 : Box := ⟨752235813985625907256592552457792444621450179181304323285886478898837999337039258410595,752235813985625907256596373433110875106558929256059002979201591225265563924814434968670⟩
def b754 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b763 : Box := ⟨-376739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-376739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b766 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b767 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b768 : Box := ⟨709663726600792554052060390706166276584345315062609699012500000000000000000000000000000,709663726600792554052512478256604273334504899572269699012500000000000000000000000000000⟩
def b769 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b770 : Box := ⟨1064495589901188831078090586059249414876517972593914548518750000000000000000000000000000,1064495589901188831078768717384906410001757349358404548518750000000000000000000000000000⟩
def b786 : Box := ⟨-2833970387470784945896415953338707148281901366150568215043709072203263852235928705201253,-2833970387470784945895498875233824453171276462454122584600061741112804202944650458181686⟩
def b787 : Box := ⟨-1583816278660399072397209794191792448258508095862757827232043263296300076338547948088548,-1583816278660399072396270179631582444856613198902906925710918356754482456266863665283594⟩
def b788 : Box := ⟨-519320688759210241319119208132543033381990123268843278713293263296300076338547948088548,-519320688759210241317501462246676034854855849544502377192168356754482456266863665283594⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c786 {x : Inputs} (h : Domain x) : b786.covers (v786 x) :=
  mul_sound (c:=b786) (c97 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c787 {x : Inputs} (h : Domain x) : b787.covers (v787 x) :=
  add_exact (c:=b787) (c90 (x:=x) h) (c786 (x:=x) h) (by decide +kernel)
private theorem c788 {x : Inputs} (h : Domain x) : b788.covers (v788 x) :=
  add_exact (c:=b788) (c770 (x:=x) h) (c787 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : slopeP x<0 := by
  rw [slopeP_eq]
  exact negative_of_box (c788 h) (by decide +kernel)

section Flow
variable {X : Type*} [TopologicalSpace X] {f : X → Inputs}
  (cz : Continuous (fun q => (f q).z)) (ca : Continuous (fun q => (f q).a))
  (cp : Continuous (fun q => (f q).p)) (cr : Continuous (fun q => (f q).r))
  (cu : Continuous (fun q => (f q).u)) (cv : Continuous (fun q => (f q).v))
  (D : ∀ q, Domain (f q))
include cz ca cp cr cu cv D

private theorem d0 : Continuous (fun q => v0 (f q)) :=
  cz
private theorem d1 : Continuous (fun q => v1 (f q)) :=
  ca
private theorem d4 : Continuous (fun q => v4 (f q)) :=
  continuous_const
private theorem d5 : Continuous (fun q => v5 (f q)) :=
  continuous_const
private theorem d6 : Continuous (fun q => v6 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d5 cz ca cp cr cu cv D)
private theorem d7 : Continuous (fun q => v7 (f q)) :=
  continuous_const
private theorem d8 : Continuous (fun q => v8 (f q)) :=
  (d6 cz ca cp cr cu cv D).add (d7 cz ca cp cr cu cv D)
private theorem d9 : Continuous (fun q => v9 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d8 cz ca cp cr cu cv D)
private theorem d10 : Continuous (fun q => v10 (f q)) :=
  continuous_const
private theorem d11 : Continuous (fun q => v11 (f q)) :=
  (d9 cz ca cp cr cu cv D).add (d10 cz ca cp cr cu cv D)
private theorem d12 : Continuous (fun q => v12 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d11 cz ca cp cr cu cv D)
private theorem d13 : Continuous (fun q => v13 (f q)) :=
  continuous_const
private theorem d14 : Continuous (fun q => v14 (f q)) :=
  (d12 cz ca cp cr cu cv D).add (d13 cz ca cp cr cu cv D)
private theorem d15 : Continuous (fun q => v15 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d14 cz ca cp cr cu cv D)
private theorem d16 : Continuous (fun q => v16 (f q)) :=
  continuous_const
private theorem d17 : Continuous (fun q => v17 (f q)) :=
  (d15 cz ca cp cr cu cv D).add (d16 cz ca cp cr cu cv D)
private theorem d18 : Continuous (fun q => v18 (f q)) :=
  continuous_const
private theorem d19 : Continuous (fun q => v19 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d20 : Continuous (fun q => v20 (f q)) :=
  continuous_const
private theorem d21 : Continuous (fun q => v21 (f q)) :=
  (d19 cz ca cp cr cu cv D).add (d20 cz ca cp cr cu cv D)
private theorem d22 : Continuous (fun q => v22 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d21 cz ca cp cr cu cv D)
private theorem d23 : Continuous (fun q => v23 (f q)) :=
  continuous_const
private theorem d24 : Continuous (fun q => v24 (f q)) :=
  (d22 cz ca cp cr cu cv D).add (d23 cz ca cp cr cu cv D)
private theorem d25 : Continuous (fun q => v25 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d24 cz ca cp cr cu cv D)
private theorem d26 : Continuous (fun q => v26 (f q)) :=
  continuous_const
private theorem d27 : Continuous (fun q => v27 (f q)) :=
  (d25 cz ca cp cr cu cv D).add (d26 cz ca cp cr cu cv D)
private theorem d28 : Continuous (fun q => v28 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d27 cz ca cp cr cu cv D)
private theorem d29 : Continuous (fun q => v29 (f q)) :=
  continuous_const
private theorem d30 : Continuous (fun q => v30 (f q)) :=
  (d28 cz ca cp cr cu cv D).add (d29 cz ca cp cr cu cv D)
private theorem d31 : Continuous (fun q => v31 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d30 cz ca cp cr cu cv D)
private theorem d32 : Continuous (fun q => v32 (f q)) :=
  continuous_const
private theorem d33 : Continuous (fun q => v33 (f q)) :=
  (d31 cz ca cp cr cu cv D).add (d32 cz ca cp cr cu cv D)
private theorem d42 : Continuous (fun q => v42 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d0 cz ca cp cr cu cv D)
private theorem d43 : Continuous (fun q => v43 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d26 cz ca cp cr cu cv D)
private theorem d44 : Continuous (fun q => v44 (f q)) :=
  (d10 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d45 : Continuous (fun q => v45 (f q)) :=
  (d44 cz ca cp cr cu cv D).neg
private theorem d46 : Continuous (fun q => v46 (f q)) :=
  (d43 cz ca cp cr cu cv D).add (d45 cz ca cp cr cu cv D)
private theorem d47 : Continuous (fun q => v47 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d46 cz ca cp cr cu cv D)
private theorem d48 : Continuous (fun q => v48 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d49 : Continuous (fun q => v49 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d23 cz ca cp cr cu cv D)
private theorem d50 : Continuous (fun q => v50 (f q)) :=
  (d7 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d51 : Continuous (fun q => v51 (f q)) :=
  (d50 cz ca cp cr cu cv D).neg
private theorem d52 : Continuous (fun q => v52 (f q)) :=
  (d49 cz ca cp cr cu cv D).add (d51 cz ca cp cr cu cv D)
private theorem d53 : Continuous (fun q => v53 (f q)) :=
  (d48 cz ca cp cr cu cv D).mul (d52 cz ca cp cr cu cv D)
private theorem d54 : Continuous (fun q => v54 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d55 : Continuous (fun q => v55 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d20 cz ca cp cr cu cv D)
private theorem d56 : Continuous (fun q => v56 (f q)) :=
  (d5 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d57 : Continuous (fun q => v57 (f q)) :=
  (d56 cz ca cp cr cu cv D).neg
private theorem d58 : Continuous (fun q => v58 (f q)) :=
  (d55 cz ca cp cr cu cv D).add (d57 cz ca cp cr cu cv D)
private theorem d59 : Continuous (fun q => v59 (f q)) :=
  (d54 cz ca cp cr cu cv D).mul (d58 cz ca cp cr cu cv D)
private theorem d60 : Continuous (fun q => v60 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d54 cz ca cp cr cu cv D)
private theorem d61 : Continuous (fun q => v61 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d62 : Continuous (fun q => v62 (f q)) :=
  (d60 cz ca cp cr cu cv D).mul (d61 cz ca cp cr cu cv D)
private theorem d63 : Continuous (fun q => v63 (f q)) :=
  (d59 cz ca cp cr cu cv D).add (d62 cz ca cp cr cu cv D)
private theorem d64 : Continuous (fun q => v64 (f q)) :=
  (d53 cz ca cp cr cu cv D).add (d63 cz ca cp cr cu cv D)
private theorem d65 : Continuous (fun q => v65 (f q)) :=
  (d47 cz ca cp cr cu cv D).add (d64 cz ca cp cr cu cv D)
private theorem d68 : Continuous (fun q => v68 (f q)) :=
  (d62 cz ca cp cr cu cv D).inv₀
      (fun q => (inv_sound (c62 (D q)) (by decide +kernel : reciprocal b62 b68)).2)
private theorem d70 : Continuous (fun q => v70 (f q)) :=
  (d65 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d71 : Continuous (fun q => v71 (f q)) :=
  (d64 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d72 : Continuous (fun q => v72 (f q)) :=
  (d63 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d73 : Continuous (fun q => v73 (f q)) :=
  (d1 cz ca cp cr cu cv D).add (d72 cz ca cp cr cu cv D)
private theorem d74 : Continuous (fun q => v74 (f q)) :=
  (d1 cz ca cp cr cu cv D).mul (d73 cz ca cp cr cu cv D)
private theorem d75 : Continuous (fun q => v75 (f q)) :=
  (d71 cz ca cp cr cu cv D).add (d74 cz ca cp cr cu cv D)
private theorem d76 : Continuous (fun q => v76 (f q)) :=
  (d1 cz ca cp cr cu cv D).mul (d75 cz ca cp cr cu cv D)
private theorem d77 : Continuous (fun q => v77 (f q)) :=
  (d70 cz ca cp cr cu cv D).add (d76 cz ca cp cr cu cv D)
private theorem d80 : Continuous (fun q => v80 (f q)) :=
  continuous_const
private theorem d81 : Continuous (fun q => v81 (f q)) :=
  (d77 cz ca cp cr cu cv D).mul (d80 cz ca cp cr cu cv D)
private theorem d82 : Continuous (fun q => v82 (f q)) :=
  continuous_const
private theorem d83 : Continuous (fun q => v83 (f q)) :=
  (d75 cz ca cp cr cu cv D).mul (d82 cz ca cp cr cu cv D)
private theorem d84 : Continuous (fun q => v84 (f q)) :=
  continuous_const
private theorem d85 : Continuous (fun q => v85 (f q)) :=
  (d77 cz ca cp cr cu cv D).mul (d84 cz ca cp cr cu cv D)
private theorem d86 : Continuous (fun q => v86 (f q)) :=
  (d85 cz ca cp cr cu cv D).neg
private theorem d87 : Continuous (fun q => v87 (f q)) :=
  (d83 cz ca cp cr cu cv D).add (d86 cz ca cp cr cu cv D)
private theorem d89 : Continuous (fun q => v89 (f q)) :=
  continuous_const
private theorem d90 : Continuous (fun q => v90 (f q)) :=
  (d87 cz ca cp cr cu cv D).mul (d89 cz ca cp cr cu cv D)
private theorem d91 : Continuous (fun q => v91 (f q)) :=
  continuous_const
private theorem d92 : Continuous (fun q => v92 (f q)) :=
  (d73 cz ca cp cr cu cv D).mul (d91 cz ca cp cr cu cv D)
private theorem d93 : Continuous (fun q => v93 (f q)) :=
  (d92 cz ca cp cr cu cv D).neg
private theorem d94 : Continuous (fun q => v94 (f q)) :=
  (d75 cz ca cp cr cu cv D).add (d93 cz ca cp cr cu cv D)
private theorem d95 : Continuous (fun q => v95 (f q)) :=
  (d77 cz ca cp cr cu cv D).neg
private theorem d96 : Continuous (fun q => v96 (f q)) :=
  (d94 cz ca cp cr cu cv D).add (d95 cz ca cp cr cu cv D)
private theorem d97 : Continuous (fun q => v97 (f q)) :=
  (d89 cz ca cp cr cu cv D).mul (d96 cz ca cp cr cu cv D)
theorem continuity : Continuous (fun q => (P (f q)).eval (f q).u) := by
  simp only [P,quartic_eval]
  exact (((((d81 cz ca cp cr cu cv D)).add ((d90 cz ca cp cr cu cv D).mul cu)).add ((d97 cz ca cp cr cu cv D).mul (cu.pow 2))).add ((d16 cz ca cp cr cu cv D).mul (cu.pow 3))).add ((d4 cz ca cp cr cu cv D).mul (cu.pow 4))
end Flow
end FullPSlope
namespace FullFLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b99 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b100 : Box := ⟨-180772805182086138856780934159485127410481268055014208162890671521312006965595436834697,-180772805182086138856720334140747875578843835235287533129596948729958713391270461522331⟩
def b101 : Box := ⟨-641439512967991565413196662573273050425503352232532683126290330145597925377825404753564,-641439512967991565412573008724224397838180308135683434488375846810700255570801613108152⟩
def b102 : Box := ⟨411630187317501354100143120975000000000000000000000000000000000000000000000000000000000,411630187317501354100203120975000000000000000000000000000000000000000000000000000000000⟩
def b103 : Box := ⟨-161970402163946897133483005958975210562202254846911733076244945516583640504219804447201,-161970402163946897133445646277781608417295379851352177183939059096651455034926579724912⟩
def b104 : Box := ⟨161970402163946897133445646277781608417295379851352177183939059096651455034926579724912,161970402163946897133483005958975210562202254846911733076244945516583640504219804447201⟩
def b105 : Box := ⟨-479469110804044668279751016295491442008207972381180505942351271048946470342898825028652,-479469110804044668279090002765249187275978053288771701412130901294116615066581808660951⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019357012195545897304098495668574166071308215252587357644114785900343824,-5753629329648536019349080033182990247311736639465260416945570815529399380798981703931412⟩
def b108 : Box := ⟨-668396116236776124535793869500098598816470872706863219087409842866313784257321872314063,-668396116236776124535155172146157885517823814915829972339946360280528088528210622314062⟩
def b109 : Box := ⟨-1738033409359524406581434808556116218626581669393724117941144831549378982848359079714,-1738033409359524406579038692573434588093904531666485734373664975356205699993420410887⟩
def b110 : Box := ⟨11616947807056689759454053889845565864479168248530685401811125684870968930328858981231,11616947807056689759481170209410523394223211847786689636029467274283623295237123643080⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759481170209410523394223211847786689636029467274283623295237123643080,-11616947807056689759454053889845565864479168248530685401811125684870968930328858981231⟩
def b113 : Box := ⟨13383052192943310240518829790589476605776788152213310363970532725716376704762876356920,13383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b114 : Box := ⟨-775387012794595598372998056909307362520287464341280150493750000000000000000000000000000,-775387012794595598372638056909307362520287464341280150493750000000000000000000000000000⟩
def b115 : Box := ⟨305103343157316503437497828086387835368659010670144883296645049491300054667422940861625,305103343157316503437665384689169370541586964189004892529739189894076315328662684826771⟩
def b116 : Box := ⟨-5302798037146997241563718719235424043763991881455844993524464233644470863749923591380,-5302798037146997241553495899530404690609211362814741250618214646725969101211177109200⟩
def b117 : Box := ⟨5302798037146997241553495899530404690609211362814741250618214646725969101211177109200,5302798037146997241563718719235424043763991881455844993524464233644470863749923591380⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799593758050000000000000000000000000000000000000000000000000000000000,376739625364997291799713758050000000000000000000000000000000000000000000000000000000000⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-1506958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b124 : Box := ⟨-906958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-906958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b125 : Box := ⟨19977741459010027331777540352821519987933046009994013671053027530584504807835617863775,19977741459010027331822417123124525416944544126257357617197402572502162289489224368930⟩
def b126 : Box := ⟨50419260694096681527086462922422743792853767504314222167652463252150403239826368658174,50419260694096681527204680505796072226157214322840550324703546406488248097381815988690⟩
def b127 : Box := ⟨-48094177613158125877907356177085557405194225216294360507642824888141823975457355927438,-48094177613158125877789186014103651808076915863087607180502822241982204624075408799901⟩
def b128 : Box := ⟨2325083080938555649179106745337186387659542288019861660009638364008579264369012730736,2325083080938555649415494491692420418080298459752943144200724164506043473306407188789⟩
def b129 : Box := ⟨-121378729618726864665543045362257684091503866782546313709680939735178805971500417842143,-121378729618726864665232872946154115536754341103977026486786656654303352730728216491177⟩
def b130 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b131 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b132 : Box := ⟨-186044729601560090250677772279662813612340457711980138339990361635991420735630987269264,-186044729601560090250381384533307579581919701540247056855799275835493956526693592811211⟩
def b133 : Box := ⟨66991083063771781234253833662742315908496133217453686290319060264821194028499582157857,66991083063771781234624006078845884463245658896022973513213343345696647269271783508823⟩
def b134 : Box := ⟨-376739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-376739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b135 : Box := ⟨-76739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-76739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917997137580500000000000000000000000000000000000000000000000000000000000,-767396253649972917995937580500000000000000000000000000000000000000000000000000000000000⟩
def b138 : Box := ⟨-13031077428951366770451875223287727441467856584646516342243195581136327116103228015130,-13031077428951366770431498145812608349874135511771818701039175124501338743720932355109⟩
def b139 : Box := ⟨-2603314958079315137621550693604109570820886389245234482472995320916660815199529878910,-2603314958079315137611631887063430820026931690472713188734095424617407937752695504154⟩
def b140 : Box := ⟨24243632766862498992042252942670678123162239197069958352252148276177408384459929967807,24243632766862498992118785938077438374160004588257002384708646327514097671438544128447⟩
def b141 : Box := ⟨-8729659904533226333333167318290428159449910275032129505379298484767199247738888193664,-8729659904533226333271279039230025942781487746476939461049426156162119271798645646401⟩
def b142 : Box := ⟨-94697201962853002758446504100469595309390788637185258749381785353274030898788822890800,-94697201962853002758436281280764575956236008118544155006475535766355529136250076408620⟩
def b143 : Box := ⟨113383052192943310240518829790589476605776788152213310363970532725716376704762876356920,113383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b144 : Box := ⟨2465266423581531040413726149089231769744690502452734554242570313657745749069713550854,2465266423581531040423385113545881248304047495305009898439708480673502506696864053766⟩
def b145 : Box := ⟨-2951717957665770139838826034132642299339151704569868668028125445743444044375138829621,-2951717957665770139826873865332392309253198128260319692082269001977885751371447901941⟩
def b146 : Box := ⟨-22958041884368188137655918823600974985483689107402257402658064781127910513689261862400,-22958041884368188137580965835504710870468267980331587357459156324554087120045515872066⟩
def b147 : Box := ⟨-25909759842033958277494744857733617284822840811972126070686190226871354558064400692021,-25909759842033958277407839700837103179721466108591907049541425326531972871416963774007⟩
def b148 : Box := ⟨27488170793517213583586334049508376608860536774592210675551894855144572370612092892507,27488170793517213583679683476570463680846649701731634312010929185992359902438929017157⟩
def b149 : Box := ⟨8266743670466029974000244772807306377170617345621560926265088462062154460519124646295,8266743670466029974059743658813371325300641598940627134244865900315641023351769331730⟩
def b150 : Box := ⟨35754914463983243557586578822315682986031154120213771601816983317206726831131217538802,35754914463983243557739427135383835006147291300672261446255795086308000925790698348887⟩
def b151 : Box := ⟨-9897954845823353163348928380627141660430926363772352777196305203830339301370408031464,-9897954845823353163276390398402124213361340504697761789815129881194471559076871419616⟩
def b152 : Box := ⟨281196670227700467369301939620590952519341597787672065993280749838503430348538081249,281196670227700467370386130585908637944416972027491500329167292179003046754024673919⟩
def b153 : Box := ⟨709676228997756025516343792618338246211527359405551568728283058701895369818702608918,709676228997756025519149841576688554662004584791369872033320192807310488745709319131⟩
def b154 : Box := ⟨1419352457995512051032687585236676492423054718811103137456566117403790739637405217836,1419352457995512051038299683153377109324009169582739744066640385614620977491418638262⟩
def b155 : Box := ⟨1791060859990447452291129787023144842309769312749384408203289505344084038286283983122,1791060859990447452298387769423511971444951334244066740881161780182786420364688617460⟩
def b156 : Box := ⟨-281196670227700467370386130585908637944416972027491500329167292179003046754024673919,-281196670227700467369301939620590952519341597787672065993280749838503430348538081249⟩
def b157 : Box := ⟨-1419352457995512051038299683153377109324009169582739744066640385614620977491418638262,-1419352457995512051032687585236676492423054718811103137456566117403790739637405217836⟩
def b158 : Box := ⟨-1791060859990447452298387769423511971444951334244066740881161780182786420364688617460,-1791060859990447452291129787023144842309769312749384408203289505344084038286283983122⟩
def b159 : Box := ⟨-1138155787767811583668997743532786156804667571795067678073359635776117547142880557013,-1138155787767811583662301454650767854478637746783611637127398825224787692883380543917⟩
def b160 : Box := ⟨-371708401994935401265700184186835479021896615432963603424595662778995680727283399624,-371708401994935401252830103869767732985760143166644664136649119729463060794865344860⟩
def b161 : Box := ⟨281196670227700467369301939620590952519341597787672065993280749838503430348538081249,281196670227700467370386130585908637944416972027491500329167292179003046754024673919⟩
def b162 : Box := ⟨1138155787767811583662301454650767854478637746783611637127398825224787692883380543917,1138155787767811583668997743532786156804667571795067678073359635776117547142880557013⟩
def b163 : Box := ⟨371708401994935401252830103869767732985760143166644664136649119729463060794865344860,371708401994935401265700184186835479021896615432963603424595662778995680727283399624⟩
def b164 : Box := ⟨2746463093809231507783028088709822722264032100240406620235851063496249179418251632103,2746463093809231507793771244131789886248464467332501398768875772852505553450888727685⟩
def b165 : Box := ⟨-24771604054266146693832443403082849430344203065188514433558791401646566865181020148104,-24771604054266146693738841957304317022916798536796839371468065690755855324274083216994⟩
def b166 : Box := ⟨36126622865978178958839408926185450719016914263380416265953632436936189891926082883662,36126622865978178959005127319570670485169187916105225049680390749086996606517981748511⟩
def b167 : Box := ⟨-11689015705813800615647316150050653631875877698016419518077466984013125721735096648924,-11689015705813800615567520185425269055671109817447146198018419386538555597363155402738⟩
def b754 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062306928991082000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b789 : Box := ⟨-9278618673660022550223306127184614112280656512607016354822858175639775103176680562679,-9278618673660022550159964923263778007637685878383779526570136373021663442663770431796⟩
def b790 : Box := ⟨26848004192318156408616102799000836606736257750773399911130774261296414788749402320983,26848004192318156408845162396306892477531502037721445523110254376065333163854211316715⟩
def b791 : Box := ⟨21311665525904293485581319578963731424686654149588809055742594152074149283616969687381,21311665525904293485763144696701225781620977122756361425983191798528210823394580966283⟩
def b792 : Box := ⟨-3459938528361853208251123824119118005657548915599705377816197249572417581564050460723,-3459938528361853207975697260603091241295821414040477945484873892227644500879502250711⟩
def b793 : Box := ⟨-2746463093809231508212308722174513424630315107920248416470466347136401212611488139109,-2746463093809231507993677990573157227337997559360979471423781985967715194743193982912⟩
def b794 : Box := ⟨-429280633464690702366283007679841796234615283640152033193236507006,-199906746441367341089533092028478072654906213115209641292305255227⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (F x).eval x.u<0 := by
  rw [evalF]
  exact negative_of_box (c794 h) (by decide +kernel)
end FullFLow
namespace FullFHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b99 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b100 : Box := ⟨-180772805182086138856780934159485127410481268055014208162890671521312006965595436834697,-180772805182086138856720334140747875578843835235287533129596948729958713391270461522331⟩
def b101 : Box := ⟨-641439512967991565413196662573273050425503352232532683126290330145597925377825404753564,-641439512967991565412573008724224397838180308135683434488375846810700255570801613108152⟩
def b102 : Box := ⟨411630187317501354100143120975000000000000000000000000000000000000000000000000000000000,411630187317501354100203120975000000000000000000000000000000000000000000000000000000000⟩
def b103 : Box := ⟨-161970402163946897133483005958975210562202254846911733076244945516583640504219804447201,-161970402163946897133445646277781608417295379851352177183939059096651455034926579724912⟩
def b104 : Box := ⟨161970402163946897133445646277781608417295379851352177183939059096651455034926579724912,161970402163946897133483005958975210562202254846911733076244945516583640504219804447201⟩
def b105 : Box := ⟨-479469110804044668279751016295491442008207972381180505942351271048946470342898825028652,-479469110804044668279090002765249187275978053288771701412130901294116615066581808660951⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019357012195545897304098495668574166071308215252587357644114785900343824,-5753629329648536019349080033182990247311736639465260416945570815529399380798981703931412⟩
def b108 : Box := ⟨-668396116236776124535793869500098598816470872706863219087409842866313784257321872314063,-668396116236776124535155172146157885517823814915829972339946360280528088528210622314062⟩
def b109 : Box := ⟨-1738033409359524406581434808556116218626581669393724117941144831549378982848359079714,-1738033409359524406579038692573434588093904531666485734373664975356205699993420410887⟩
def b110 : Box := ⟨11616947807056689759454053889845565864479168248530685401811125684870968930328858981231,11616947807056689759481170209410523394223211847786689636029467274283623295237123643080⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759481170209410523394223211847786689636029467274283623295237123643080,-11616947807056689759454053889845565864479168248530685401811125684870968930328858981231⟩
def b113 : Box := ⟨13383052192943310240518829790589476605776788152213310363970532725716376704762876356920,13383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b114 : Box := ⟨-775387012794595598372998056909307362520287464341280150493750000000000000000000000000000,-775387012794595598372638056909307362520287464341280150493750000000000000000000000000000⟩
def b115 : Box := ⟨305103343157316503437497828086387835368659010670144883296645049491300054667422940861625,305103343157316503437665384689169370541586964189004892529739189894076315328662684826771⟩
def b116 : Box := ⟨-5302798037146997241563718719235424043763991881455844993524464233644470863749923591380,-5302798037146997241553495899530404690609211362814741250618214646725969101211177109200⟩
def b117 : Box := ⟨5302798037146997241553495899530404690609211362814741250618214646725969101211177109200,5302798037146997241563718719235424043763991881455844993524464233644470863749923591380⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799593758050000000000000000000000000000000000000000000000000000000000,376739625364997291799713758050000000000000000000000000000000000000000000000000000000000⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-1506958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b124 : Box := ⟨-906958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-906958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b125 : Box := ⟨19977741459010027331777540352821519987933046009994013671053027530584504807835617863775,19977741459010027331822417123124525416944544126257357617197402572502162289489224368930⟩
def b126 : Box := ⟨50419260694096681527086462922422743792853767504314222167652463252150403239826368658174,50419260694096681527204680505796072226157214322840550324703546406488248097381815988690⟩
def b127 : Box := ⟨-48094177613158125877907356177085557405194225216294360507642824888141823975457355927438,-48094177613158125877789186014103651808076915863087607180502822241982204624075408799901⟩
def b128 : Box := ⟨2325083080938555649179106745337186387659542288019861660009638364008579264369012730736,2325083080938555649415494491692420418080298459752943144200724164506043473306407188789⟩
def b129 : Box := ⟨-121378729618726864665543045362257684091503866782546313709680939735178805971500417842143,-121378729618726864665232872946154115536754341103977026486786656654303352730728216491177⟩
def b130 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b131 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b132 : Box := ⟨-186044729601560090250677772279662813612340457711980138339990361635991420735630987269264,-186044729601560090250381384533307579581919701540247056855799275835493956526693592811211⟩
def b133 : Box := ⟨66991083063771781234253833662742315908496133217453686290319060264821194028499582157857,66991083063771781234624006078845884463245658896022973513213343345696647269271783508823⟩
def b134 : Box := ⟨-376739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-376739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b135 : Box := ⟨-76739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-76739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917997137580500000000000000000000000000000000000000000000000000000000000,-767396253649972917995937580500000000000000000000000000000000000000000000000000000000000⟩
def b138 : Box := ⟨-13031077428951366770451875223287727441467856584646516342243195581136327116103228015130,-13031077428951366770431498145812608349874135511771818701039175124501338743720932355109⟩
def b139 : Box := ⟨-2603314958079315137621550693604109570820886389245234482472995320916660815199529878910,-2603314958079315137611631887063430820026931690472713188734095424617407937752695504154⟩
def b140 : Box := ⟨24243632766862498992042252942670678123162239197069958352252148276177408384459929967807,24243632766862498992118785938077438374160004588257002384708646327514097671438544128447⟩
def b141 : Box := ⟨-8729659904533226333333167318290428159449910275032129505379298484767199247738888193664,-8729659904533226333271279039230025942781487746476939461049426156162119271798645646401⟩
def b142 : Box := ⟨-94697201962853002758446504100469595309390788637185258749381785353274030898788822890800,-94697201962853002758436281280764575956236008118544155006475535766355529136250076408620⟩
def b143 : Box := ⟨113383052192943310240518829790589476605776788152213310363970532725716376704762876356920,113383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b144 : Box := ⟨2465266423581531040413726149089231769744690502452734554242570313657745749069713550854,2465266423581531040423385113545881248304047495305009898439708480673502506696864053766⟩
def b145 : Box := ⟨-2951717957665770139838826034132642299339151704569868668028125445743444044375138829621,-2951717957665770139826873865332392309253198128260319692082269001977885751371447901941⟩
def b146 : Box := ⟨-22958041884368188137655918823600974985483689107402257402658064781127910513689261862400,-22958041884368188137580965835504710870468267980331587357459156324554087120045515872066⟩
def b147 : Box := ⟨-25909759842033958277494744857733617284822840811972126070686190226871354558064400692021,-25909759842033958277407839700837103179721466108591907049541425326531972871416963774007⟩
def b148 : Box := ⟨27488170793517213583586334049508376608860536774592210675551894855144572370612092892507,27488170793517213583679683476570463680846649701731634312010929185992359902438929017157⟩
def b149 : Box := ⟨8266743670466029974000244772807306377170617345621560926265088462062154460519124646295,8266743670466029974059743658813371325300641598940627134244865900315641023351769331730⟩
def b150 : Box := ⟨35754914463983243557586578822315682986031154120213771601816983317206726831131217538802,35754914463983243557739427135383835006147291300672261446255795086308000925790698348887⟩
def b151 : Box := ⟨-9897954845823353163348928380627141660430926363772352777196305203830339301370408031464,-9897954845823353163276390398402124213361340504697761789815129881194471559076871419616⟩
def b152 : Box := ⟨281196670227700467369301939620590952519341597787672065993280749838503430348538081249,281196670227700467370386130585908637944416972027491500329167292179003046754024673919⟩
def b153 : Box := ⟨709676228997756025516343792618338246211527359405551568728283058701895369818702608918,709676228997756025519149841576688554662004584791369872033320192807310488745709319131⟩
def b154 : Box := ⟨1419352457995512051032687585236676492423054718811103137456566117403790739637405217836,1419352457995512051038299683153377109324009169582739744066640385614620977491418638262⟩
def b155 : Box := ⟨1791060859990447452291129787023144842309769312749384408203289505344084038286283983122,1791060859990447452298387769423511971444951334244066740881161780182786420364688617460⟩
def b156 : Box := ⟨-281196670227700467370386130585908637944416972027491500329167292179003046754024673919,-281196670227700467369301939620590952519341597787672065993280749838503430348538081249⟩
def b157 : Box := ⟨-1419352457995512051038299683153377109324009169582739744066640385614620977491418638262,-1419352457995512051032687585236676492423054718811103137456566117403790739637405217836⟩
def b158 : Box := ⟨-1791060859990447452298387769423511971444951334244066740881161780182786420364688617460,-1791060859990447452291129787023144842309769312749384408203289505344084038286283983122⟩
def b159 : Box := ⟨-1138155787767811583668997743532786156804667571795067678073359635776117547142880557013,-1138155787767811583662301454650767854478637746783611637127398825224787692883380543917⟩
def b160 : Box := ⟨-371708401994935401265700184186835479021896615432963603424595662778995680727283399624,-371708401994935401252830103869767732985760143166644664136649119729463060794865344860⟩
def b161 : Box := ⟨281196670227700467369301939620590952519341597787672065993280749838503430348538081249,281196670227700467370386130585908637944416972027491500329167292179003046754024673919⟩
def b162 : Box := ⟨1138155787767811583662301454650767854478637746783611637127398825224787692883380543917,1138155787767811583668997743532786156804667571795067678073359635776117547142880557013⟩
def b163 : Box := ⟨371708401994935401252830103869767732985760143166644664136649119729463060794865344860,371708401994935401265700184186835479021896615432963603424595662778995680727283399624⟩
def b164 : Box := ⟨2746463093809231507783028088709822722264032100240406620235851063496249179418251632103,2746463093809231507793771244131789886248464467332501398768875772852505553450888727685⟩
def b165 : Box := ⟨-24771604054266146693832443403082849430344203065188514433558791401646566865181020148104,-24771604054266146693738841957304317022916798536796839371468065690755855324274083216994⟩
def b166 : Box := ⟨36126622865978178958839408926185450719016914263380416265953632436936189891926082883662,36126622865978178959005127319570670485169187916105225049680390749086996606517981748511⟩
def b167 : Box := ⟨-11689015705813800615647316150050653631875877698016419518077466984013125721735096648924,-11689015705813800615567520185425269055671109817447146198018419386538555597363155402738⟩
def b754 : Box := ⟨79378956339712062312928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b789 : Box := ⟨-9278618673660022550924647069533442149219495481610055572735410837520760274261328581720,-9278618673660022550861305865612606044571737089509295669910402962068492214544875594988⟩
def b790 : Box := ⟨26848004192318156407914761856652008569797418781770360693218221599415429617664754301942,26848004192318156408143821453958064440597450826595929379769987787018504391973106153523⟩
def b791 : Box := ⟨21311665525904293486635482710083219456148141493356852723193599888223949943920691492808,21311665525904293486817307827820713813100008514598018611960777695420939814586572051123⟩
def b792 : Box := ⟨-3459938528361853207196960692999629974196061571831661710365191513422616921260328655296,-3459938528361853206921534129483603209816790022198820759507287995334915509687511165871⟩
def b793 : Box := ⟨-2746463093809231507583121342275544592337743815720529311843574393213862698153868466988,-2746463093809231507364490610674188395014974391089726990929876293521667359130456427830⟩
def b794 : Box := ⟨199906746434278129926288284519877308392276670282386481264383165115,429280633457601491233490076242774407838999479330838194320432299855⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(F x).eval x.u := by
  rw [evalF]
  exact positive_of_box (c794 h) (by decide +kernel)
end FullFHigh
namespace FullFSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863444640000000000000000000000000000000000000000000000000000000000,47744274615695296768864044640000000000000000000000000000000000000000000000000000000000⟩
def b2 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b3 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173454473207280095563733442836803310080000000000000000000000,-2931357689791312603291434563173034473207280095563733442836803310080000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826545526792719904436266557163196689920000000000000000000000,2668642310208687396708565436826965526792719904436266557163196689920000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964387461837348930678370383679735718322846298350959265545100,1201962486149232998653474041964710062895527894007132065325540919399185934346181078872959⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035612538162651069321629616320264281677153701649040734454900,-198037513850767001346525958035289937104472105992867934674459080600814065653818921127041⟩
def b15 : Box := ⟨-89196540723461315467218183675717005866356515936612727835757880127330914431004636312032,-89196540723461315467218183675561803749998589279089364544147477974651642440561009656315⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324282994133643484063387272164242119872669085568995363687968,10803459276538684532781816324438196250001410720910635455852522025348357559438990343685⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977445201508594586057447963201381831680000000000000000000000,-12185493266992437536328490217975795201508594586057447963201381831680000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022554798491405413942552036798618168320000000000000000000000,17814506733007562463671509782024204798491405413942552036798618168320000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733133599909385965360875030901737003173426088366245871977427459,8023693816296263593461737733135233798425956388479710472623819519666012936516569105029300⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266866400090614034639124969098262996826573911633754128022572541,-3976306183703736406538262266864766201574043611520289527376180480333987063483430894970700⟩
def b28 : Box := ⟨-1790937229756117359131446320667448217614420484371279258169317008964617913612870552352463,-1790937229756117359131446320666513495014442915359580330952276143364806487936127733347862⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679332551782385579515628720741830682991035382086387129447647537,209062770243882640868553679333486504985557084640419669047723856635193512063872266652138⟩
def b31 : Box := ⟨94162340948544945920599106362653710098380364222662305385157182068458392452218500344321,94162340948544945920599106363085164393859546641188868023638824381909480168416947701991⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637346289901619635777337694614842817931541607547781499655679,-5837659051455054079400893636914835606140453358811131976361175618090519831583052298009⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958932583550000169286509276254702302643041802907132678841242200,-1296415113184642143933817958913959296037218087606472659709054384720290268279443642556160⟩
def b44 : Box := ⟨-326908906881483028446450043691392234490699603530910898431197804166330022675763980718024,-326908906881483028446450043667230793943865388093423390676225834613069110568650928688504⟩
def b45 : Box := ⟨326908906881483028446450043667230793943865388093423390676225834613069110568650928688504,326908906881483028446450043691392234490699603530910898431197804166330022675763980718024⟩
def b46 : Box := ⟨-969506206303159115487367915265352756056303898415852864026076808428733796564027912553696,-969506206303159115487367915222567061546518484075561761277856580553960245603679661838136⟩
def b47 : Box := ⟨-196676144283747166653471780390789104064510415492454053373563248603158147111470615756913,-196676144283747166653471780382065837949098188909064923792385148549505249942556694538034⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897284898240093045219016181649272635961800725670698609106390400,3241037782961605359834544897331458875000423216273190636755756607604507267831697103105500⟩
def b50 : Box := ⟨490363360322224542669675065500846190915798082140135086014338751919603665852976393032756,490363360322224542669675065537088351736049405296366347646796706249495034013645971077036⟩
def b51 : Box := ⟨-490363360322224542669675065537088351736049405296366347646796706249495034013645971077036,-490363360322224542669675065500846190915798082140135086014338751919603665852976393032756⟩
def b52 : Box := ⟨2750674422639380817164869831747809888356995813719815301625839255551230636684963135313364,2750674422639380817164869831830612684084625134133055550741417855684903601978720710072744⟩
def b53 : Box := ⟨251327972210752609878633057723182441129193015580430079109221581110722346581413279217556,251327972210752609878633057730831799135362128086977878876743101625513756401872908410788⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387064604762500465537900509700431332268364957994614866813416050,-3565141561257765895817999387013388064102349740917799814199899557980798237768470017029440⟩
def b56 : Box := ⟨-245181680161112271334837532768544175868024702648183173823398353124747517006822985538518,-245181680161112271334837532750423095457899041070067543007169375959801832926488196516378⟩
def b57 : Box := ⟨245181680161112271334837532750423095457899041070067543007169375959801832926488196516378,245181680161112271334837532768544175868024702648183173823398353124747517006822985538518⟩
def b58 : Box := ⟨-3319959881096653624483161854314181667042566496830442157424162892405156161688378616899672,-3319959881096653624483161854244843888234325038269616640376501204856050720761647031490922⟩
def b59 : Box := ⟨-136626524141808462649488830613412203825648232277618775733344032662443181858704296365105,-136626524141808462649488830610498073051495128153803351252520712110567626010776153004340⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754805355225640939896367119925679959823192319295107388006811776,1426056624503106358327199754825841905000186215160203880172532907345983197845946725366420⟩
def b62 : Box := ⟨26432576668022384649490426079682790833865363077854333485786530598308143610878929639720,26432576668022384649490426080077191951669422006101615827243817753391615863494023649437⟩
def b63 : Box := ⟨-110193947473786077999998404533729412991782869199764442247557502064135038247825366725385,-110193947473786077999998404530420881099825706147701735425276894357176010147282129354903⟩
def b64 : Box := ⟨141134024736966531878634653189453028137410146380665636861664079046587308333587912492171,141134024736966531878634653200410918035536421939276143451466207268337746254590779055885⟩
def b65 : Box := ⟨-55542119546780634774837127201336075927100269111788416511899169556570838777882703264742,-55542119546780634774837127181654919913561766969788780340918941281167503687965915482149⟩
def b68 : Box := ⟨378321043975171925756343887931396414778331244235977109991671540372391643119706737775996,378321043975171925756343887937041352254786877872223676022920032761236103041944633519464⟩
def b70 : Box := ⟨-210127526515318527192415939263090045818045685756626079639827812837897485727052591821998,-210127526515318527192415939185496772999730485155246941946268858444080982092126834991476⟩
def b71 : Box := ⟨533939715789069176889089399522023112801625409968926984568746762064907281290500450751692,533939715789069176889089399571446043716273827333618903177776047281196271066993847376971⟩
def b72 : Box := ⟨-416886892480280081525441257824485127410481268055014208162890671521312006965595436834697,-416886892480280081525441257805747875578843835235287533129596948729958713391270461522331⟩
def b73 : Box := ⟨-369142617864584784756577813184485127410481268055014208162890671521312006965595436834697,-369142617864584784756577213165747875578843835235287533129596948729958713391270461522331⟩
def b74 : Box := ⟨-176244465196834045158199776031609125298114365523895768227577633179483556387952892064235,-176244465196834045158197274701308278647693839993203198028011466526958781326990697675955⟩
def b75 : Box := ⟨357695250592235131730889623490413987503511044445031216341169128885423724902547558687457,357695250592235131730892124870137765068579987340415705149764580754237489740003149701016⟩
def b76 : Box := ⟨170779002730056198679848756820461442904951618749966403319861225705539868514213182089766,170779002730056198679852097257569497996872676943532111104455875721704848494407261424735⟩
def b77 : Box := ⟨-39348523785262328512567182442628602913094067006659676319966587132357617212839409732232,-39348523785262328512563841927927275002857808211714830841812982722376133597719573566741⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026030195353083138292172657531304849506250000000000000000000000000000,354831863300396277026256239128302136667252449786134849506250000000000000000000000000000⟩
def b99 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b100 : Box := ⟨-180772805182086138856780934159485127410481268055014208162890671521312006965595436834697,-180772805182086138856720334140747875578843835235287533129596948729958713391270461522331⟩
def b101 : Box := ⟨-641439512967991565413196662573273050425503352232532683126290330145597925377825404753564,-641439512967991565412573008724224397838180308135683434488375846810700255570801613108152⟩
def b102 : Box := ⟨411630187317501354100143120975000000000000000000000000000000000000000000000000000000000,411630187317501354100203120975000000000000000000000000000000000000000000000000000000000⟩
def b103 : Box := ⟨-161970402163946897133483005958975210562202254846911733076244945516583640504219804447201,-161970402163946897133445646277781608417295379851352177183939059096651455034926579724912⟩
def b104 : Box := ⟨161970402163946897133445646277781608417295379851352177183939059096651455034926579724912,161970402163946897133483005958975210562202254846911733076244945516583640504219804447201⟩
def b105 : Box := ⟨-479469110804044668279751016295491442008207972381180505942351271048946470342898825028652,-479469110804044668279090002765249187275978053288771701412130901294116615066581808660951⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019357012195545897304098495668574166071308215252587357644114785900343824,-5753629329648536019349080033182990247311736639465260416945570815529399380798981703931412⟩
def b108 : Box := ⟨-668396116236776124535793869500098598816470872706863219087409842866313784257321872314063,-668396116236776124535155172146157885517823814915829972339946360280528088528210622314062⟩
def b109 : Box := ⟨-1738033409359524406581434808556116218626581669393724117941144831549378982848359079714,-1738033409359524406579038692573434588093904531666485734373664975356205699993420410887⟩
def b110 : Box := ⟨11616947807056689759454053889845565864479168248530685401811125684870968930328858981231,11616947807056689759481170209410523394223211847786689636029467274283623295237123643080⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759481170209410523394223211847786689636029467274283623295237123643080,-11616947807056689759454053889845565864479168248530685401811125684870968930328858981231⟩
def b113 : Box := ⟨13383052192943310240518829790589476605776788152213310363970532725716376704762876356920,13383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b114 : Box := ⟨-775387012794595598372998056909307362520287464341280150493750000000000000000000000000000,-775387012794595598372638056909307362520287464341280150493750000000000000000000000000000⟩
def b115 : Box := ⟨305103343157316503437497828086387835368659010670144883296645049491300054667422940861625,305103343157316503437665384689169370541586964189004892529739189894076315328662684826771⟩
def b116 : Box := ⟨-5302798037146997241563718719235424043763991881455844993524464233644470863749923591380,-5302798037146997241553495899530404690609211362814741250618214646725969101211177109200⟩
def b117 : Box := ⟨5302798037146997241553495899530404690609211362814741250618214646725969101211177109200,5302798037146997241563718719235424043763991881455844993524464233644470863749923591380⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799593758050000000000000000000000000000000000000000000000000000000000,376739625364997291799713758050000000000000000000000000000000000000000000000000000000000⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-1506958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b124 : Box := ⟨-906958501459989167198855032200000000000000000000000000000000000000000000000000000000000,-906958501459989167198375032200000000000000000000000000000000000000000000000000000000000⟩
def b125 : Box := ⟨19977741459010027331777540352821519987933046009994013671053027530584504807835617863775,19977741459010027331822417123124525416944544126257357617197402572502162289489224368930⟩
def b126 : Box := ⟨50419260694096681527086462922422743792853767504314222167652463252150403239826368658174,50419260694096681527204680505796072226157214322840550324703546406488248097381815988690⟩
def b127 : Box := ⟨-48094177613158125877907356177085557405194225216294360507642824888141823975457355927438,-48094177613158125877789186014103651808076915863087607180502822241982204624075408799901⟩
def b128 : Box := ⟨2325083080938555649179106745337186387659542288019861660009638364008579264369012730736,2325083080938555649415494491692420418080298459752943144200724164506043473306407188789⟩
def b129 : Box := ⟨-121378729618726864665543045362257684091503866782546313709680939735178805971500417842143,-121378729618726864665232872946154115536754341103977026486786656654303352730728216491177⟩
def b130 : Box := ⟨-188369812682498645899856879025000000000000000000000000000000000000000000000000000000000,-188369812682498645899796879025000000000000000000000000000000000000000000000000000000000⟩
def b131 : Box := ⟨188369812682498645899796879025000000000000000000000000000000000000000000000000000000000,188369812682498645899856879025000000000000000000000000000000000000000000000000000000000⟩
def b132 : Box := ⟨-186044729601560090250677772279662813612340457711980138339990361635991420735630987269264,-186044729601560090250381384533307579581919701540247056855799275835493956526693592811211⟩
def b133 : Box := ⟨66991083063771781234253833662742315908496133217453686290319060264821194028499582157857,66991083063771781234624006078845884463245658896022973513213343345696647269271783508823⟩
def b134 : Box := ⟨-376739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-376739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b135 : Box := ⟨-76739625364997291799713758050000000000000000000000000000000000000000000000000000000000,-76739625364997291799593758050000000000000000000000000000000000000000000000000000000000⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917997137580500000000000000000000000000000000000000000000000000000000000,-767396253649972917995937580500000000000000000000000000000000000000000000000000000000000⟩
def b138 : Box := ⟨-13031077428951366770451875223287727441467856584646516342243195581136327116103228015130,-13031077428951366770431498145812608349874135511771818701039175124501338743720932355109⟩
def b139 : Box := ⟨-2603314958079315137621550693604109570820886389245234482472995320916660815199529878910,-2603314958079315137611631887063430820026931690472713188734095424617407937752695504154⟩
def b140 : Box := ⟨24243632766862498992042252942670678123162239197069958352252148276177408384459929967807,24243632766862498992118785938077438374160004588257002384708646327514097671438544128447⟩
def b141 : Box := ⟨-8729659904533226333333167318290428159449910275032129505379298484767199247738888193664,-8729659904533226333271279039230025942781487746476939461049426156162119271798645646401⟩
def b142 : Box := ⟨-94697201962853002758446504100469595309390788637185258749381785353274030898788822890800,-94697201962853002758436281280764575956236008118544155006475535766355529136250076408620⟩
def b143 : Box := ⟨113383052192943310240518829790589476605776788152213310363970532725716376704762876356920,113383052192943310240545946110154434135520831751469314598188874315129031069671141018769⟩
def b145 : Box := ⟨-2951717957665770139838826034132642299339151704569868668028125445743444044375138829621,-2951717957665770139826873865332392309253198128260319692082269001977885751371447901941⟩
def b146 : Box := ⟨-22958041884368188137655918823600974985483689107402257402658064781127910513689261862400,-22958041884368188137580965835504710870468267980331587357459156324554087120045515872066⟩
def b147 : Box := ⟨-25909759842033958277494744857733617284822840811972126070686190226871354558064400692021,-25909759842033958277407839700837103179721466108591907049541425326531972871416963774007⟩
def b148 : Box := ⟨27488170793517213583586334049508376608860536774592210675551894855144572370612092892507,27488170793517213583679683476570463680846649701731634312010929185992359902438929017157⟩
def b149 : Box := ⟨8266743670466029974000244772807306377170617345621560926265088462062154460519124646295,8266743670466029974059743658813371325300641598940627134244865900315641023351769331730⟩
def b150 : Box := ⟨35754914463983243557586578822315682986031154120213771601816983317206726831131217538802,35754914463983243557739427135383835006147291300672261446255795086308000925790698348887⟩
def b151 : Box := ⟨-9897954845823353163348928380627141660430926363772352777196305203830339301370408031464,-9897954845823353163276390398402124213361340504697761789815129881194471559076871419616⟩
def b152 : Box := ⟨281196670227700467369301939620590952519341597787672065993280749838503430348538081249,281196670227700467370386130585908637944416972027491500329167292179003046754024673919⟩
def b153 : Box := ⟨709676228997756025516343792618338246211527359405551568728283058701895369818702608918,709676228997756025519149841576688554662004584791369872033320192807310488745709319131⟩
def b154 : Box := ⟨1419352457995512051032687585236676492423054718811103137456566117403790739637405217836,1419352457995512051038299683153377109324009169582739744066640385614620977491418638262⟩
def b155 : Box := ⟨1791060859990447452291129787023144842309769312749384408203289505344084038286283983122,1791060859990447452298387769423511971444951334244066740881161780182786420364688617460⟩
def b157 : Box := ⟨-1419352457995512051038299683153377109324009169582739744066640385614620977491418638262,-1419352457995512051032687585236676492423054718811103137456566117403790739637405217836⟩
def b158 : Box := ⟨-1791060859990447452298387769423511971444951334244066740881161780182786420364688617460,-1791060859990447452291129787023144842309769312749384408203289505344084038286283983122⟩
def b159 : Box := ⟨-1138155787767811583668997743532786156804667571795067678073359635776117547142880557013,-1138155787767811583662301454650767854478637746783611637127398825224787692883380543917⟩
def b160 : Box := ⟨-371708401994935401265700184186835479021896615432963603424595662778995680727283399624,-371708401994935401252830103869767732985760143166644664136649119729463060794865344860⟩
def b162 : Box := ⟨1138155787767811583662301454650767854478637746783611637127398825224787692883380543917,1138155787767811583668997743532786156804667571795067678073359635776117547142880557013⟩
def b163 : Box := ⟨371708401994935401252830103869767732985760143166644664136649119729463060794865344860,371708401994935401265700184186835479021896615432963603424595662778995680727283399624⟩
def b165 : Box := ⟨-24771604054266146693832443403082849430344203065188514433558791401646566865181020148104,-24771604054266146693738841957304317022916798536796839371468065690755855324274083216994⟩
def b166 : Box := ⟨36126622865978178958839408926185450719016914263380416265953632436936189891926082883662,36126622865978178959005127319570670485169187916105225049680390749086996606517981748511⟩
def b167 : Box := ⟨-11689015705813800615647316150050653631875877698016419518077466984013125721735096648924,-11689015705813800615567520185425269055671109817447146198018419386538555597363155402738⟩
def b754 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b755 : Box := ⟨79378956339712062306928991082000000000000000000000000000000000000000000000000000000000,79378956339712062312928991082000000000000000000000000000000000000000000000000000000000⟩
def b763 : Box := ⟨158757912679424124613857982164000000000000000000000000000000000000000000000000000000000,158757912679424124625857982164000000000000000000000000000000000000000000000000000000000⟩
def b766 : Box := ⟨63010187095819138084662350332717457742970677346144355307240000000000000000000000000000,63010187095819138094187825093482905220162156275984355307240000000000000000000000000000⟩
def b767 : Box := ⟨63010187095819138084662350332717457742970677346144355307240000000000000000000000000000,63010187095819138094187825093482905220162156275984355307240000000000000000000000000000⟩
def b768 : Box := ⟨126020374191638276169324700665434915485941354692288710614480000000000000000000000000000,126020374191638276188375650186965810440324312551968710614480000000000000000000000000000⟩
def b769 : Box := ⟨63010187095819138084662350332717457742970677346144355307240000000000000000000000000000,63010187095819138094187825093482905220162156275984355307240000000000000000000000000000⟩
def b770 : Box := ⟨189030561287457414253987050998152373228912032038433065921720000000000000000000000000000,189030561287457414282563475280448715660486468827953065921720000000000000000000000000000⟩
def b795 : Box := ⟨57353872383594506450398879615692492890097964922011808626845659062588516940937070190924,57353872383594506454997165421874126126114891519316370095130719611912717197680928493649⟩
def b796 : Box := ⟨32582268329328359756566436212609643459753761856823294193286867660941950075756050042820,32582268329328359761258323464569809103198092982519530723662653921156861873406845276655⟩
def b797 : Box := ⟨-22095811997678879222194663409165153179293616509660535900110733496619400507515184646610,-22095811997678879218703521926831439631688482993182750177416050197385502817395179506789⟩
def b798 : Box := ⟨10486456331649480534371772803444490280460145347162758293176134164322549568240865396210,10486456331649480542554801537738369471509609989336780546246603723771359056011665769866⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c795 {x : Inputs} (h : Domain x) : b795.covers (v795 x) :=
  mul_sound (c:=b795) (c166 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c796 {x : Inputs} (h : Domain x) : b796.covers (v796 x) :=
  add_exact (c:=b796) (c165 (x:=x) h) (c795 (x:=x) h) (by decide +kernel)
private theorem c797 {x : Inputs} (h : Domain x) : b797.covers (v797 x) :=
  mul_sound (c:=b797) (c167 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c798 {x : Inputs} (h : Domain x) : b798.covers (v798 x) :=
  add_exact (c:=b798) (c796 (x:=x) h) (c797 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeF x := by
  rw [slopeF_eq]
  exact positive_of_box (c798 h) (by decide +kernel)

section Flow
variable {X : Type*} [TopologicalSpace X] {f : X → Inputs}
  (cz : Continuous (fun q => (f q).z)) (ca : Continuous (fun q => (f q).a))
  (cp : Continuous (fun q => (f q).p)) (cr : Continuous (fun q => (f q).r))
  (cu : Continuous (fun q => (f q).u)) (cv : Continuous (fun q => (f q).v))
  (D : ∀ q, Domain (f q))
include cz ca cp cr cu cv D

private theorem d0 : Continuous (fun q => v0 (f q)) :=
  cz
private theorem d1 : Continuous (fun q => v1 (f q)) :=
  ca
private theorem d2 : Continuous (fun q => v2 (f q)) :=
  cp
private theorem d4 : Continuous (fun q => v4 (f q)) :=
  continuous_const
private theorem d5 : Continuous (fun q => v5 (f q)) :=
  continuous_const
private theorem d6 : Continuous (fun q => v6 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d5 cz ca cp cr cu cv D)
private theorem d7 : Continuous (fun q => v7 (f q)) :=
  continuous_const
private theorem d8 : Continuous (fun q => v8 (f q)) :=
  (d6 cz ca cp cr cu cv D).add (d7 cz ca cp cr cu cv D)
private theorem d9 : Continuous (fun q => v9 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d8 cz ca cp cr cu cv D)
private theorem d10 : Continuous (fun q => v10 (f q)) :=
  continuous_const
private theorem d11 : Continuous (fun q => v11 (f q)) :=
  (d9 cz ca cp cr cu cv D).add (d10 cz ca cp cr cu cv D)
private theorem d12 : Continuous (fun q => v12 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d11 cz ca cp cr cu cv D)
private theorem d13 : Continuous (fun q => v13 (f q)) :=
  continuous_const
private theorem d14 : Continuous (fun q => v14 (f q)) :=
  (d12 cz ca cp cr cu cv D).add (d13 cz ca cp cr cu cv D)
private theorem d15 : Continuous (fun q => v15 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d14 cz ca cp cr cu cv D)
private theorem d16 : Continuous (fun q => v16 (f q)) :=
  continuous_const
private theorem d17 : Continuous (fun q => v17 (f q)) :=
  (d15 cz ca cp cr cu cv D).add (d16 cz ca cp cr cu cv D)
private theorem d18 : Continuous (fun q => v18 (f q)) :=
  continuous_const
private theorem d19 : Continuous (fun q => v19 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d20 : Continuous (fun q => v20 (f q)) :=
  continuous_const
private theorem d21 : Continuous (fun q => v21 (f q)) :=
  (d19 cz ca cp cr cu cv D).add (d20 cz ca cp cr cu cv D)
private theorem d22 : Continuous (fun q => v22 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d21 cz ca cp cr cu cv D)
private theorem d23 : Continuous (fun q => v23 (f q)) :=
  continuous_const
private theorem d24 : Continuous (fun q => v24 (f q)) :=
  (d22 cz ca cp cr cu cv D).add (d23 cz ca cp cr cu cv D)
private theorem d25 : Continuous (fun q => v25 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d24 cz ca cp cr cu cv D)
private theorem d26 : Continuous (fun q => v26 (f q)) :=
  continuous_const
private theorem d27 : Continuous (fun q => v27 (f q)) :=
  (d25 cz ca cp cr cu cv D).add (d26 cz ca cp cr cu cv D)
private theorem d28 : Continuous (fun q => v28 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d27 cz ca cp cr cu cv D)
private theorem d29 : Continuous (fun q => v29 (f q)) :=
  continuous_const
private theorem d30 : Continuous (fun q => v30 (f q)) :=
  (d28 cz ca cp cr cu cv D).add (d29 cz ca cp cr cu cv D)
private theorem d31 : Continuous (fun q => v31 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d30 cz ca cp cr cu cv D)
private theorem d32 : Continuous (fun q => v32 (f q)) :=
  continuous_const
private theorem d33 : Continuous (fun q => v33 (f q)) :=
  (d31 cz ca cp cr cu cv D).add (d32 cz ca cp cr cu cv D)
private theorem d42 : Continuous (fun q => v42 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d0 cz ca cp cr cu cv D)
private theorem d43 : Continuous (fun q => v43 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d26 cz ca cp cr cu cv D)
private theorem d44 : Continuous (fun q => v44 (f q)) :=
  (d10 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d45 : Continuous (fun q => v45 (f q)) :=
  (d44 cz ca cp cr cu cv D).neg
private theorem d46 : Continuous (fun q => v46 (f q)) :=
  (d43 cz ca cp cr cu cv D).add (d45 cz ca cp cr cu cv D)
private theorem d47 : Continuous (fun q => v47 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d46 cz ca cp cr cu cv D)
private theorem d48 : Continuous (fun q => v48 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d49 : Continuous (fun q => v49 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d23 cz ca cp cr cu cv D)
private theorem d50 : Continuous (fun q => v50 (f q)) :=
  (d7 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d51 : Continuous (fun q => v51 (f q)) :=
  (d50 cz ca cp cr cu cv D).neg
private theorem d52 : Continuous (fun q => v52 (f q)) :=
  (d49 cz ca cp cr cu cv D).add (d51 cz ca cp cr cu cv D)
private theorem d53 : Continuous (fun q => v53 (f q)) :=
  (d48 cz ca cp cr cu cv D).mul (d52 cz ca cp cr cu cv D)
private theorem d54 : Continuous (fun q => v54 (f q)) :=
  (d42 cz ca cp cr cu cv D).mul (d42 cz ca cp cr cu cv D)
private theorem d55 : Continuous (fun q => v55 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d20 cz ca cp cr cu cv D)
private theorem d56 : Continuous (fun q => v56 (f q)) :=
  (d5 cz ca cp cr cu cv D).mul (d33 cz ca cp cr cu cv D)
private theorem d57 : Continuous (fun q => v57 (f q)) :=
  (d56 cz ca cp cr cu cv D).neg
private theorem d58 : Continuous (fun q => v58 (f q)) :=
  (d55 cz ca cp cr cu cv D).add (d57 cz ca cp cr cu cv D)
private theorem d59 : Continuous (fun q => v59 (f q)) :=
  (d54 cz ca cp cr cu cv D).mul (d58 cz ca cp cr cu cv D)
private theorem d60 : Continuous (fun q => v60 (f q)) :=
  (d0 cz ca cp cr cu cv D).mul (d54 cz ca cp cr cu cv D)
private theorem d61 : Continuous (fun q => v61 (f q)) :=
  (d17 cz ca cp cr cu cv D).mul (d18 cz ca cp cr cu cv D)
private theorem d62 : Continuous (fun q => v62 (f q)) :=
  (d60 cz ca cp cr cu cv D).mul (d61 cz ca cp cr cu cv D)
private theorem d63 : Continuous (fun q => v63 (f q)) :=
  (d59 cz ca cp cr cu cv D).add (d62 cz ca cp cr cu cv D)
private theorem d64 : Continuous (fun q => v64 (f q)) :=
  (d53 cz ca cp cr cu cv D).add (d63 cz ca cp cr cu cv D)
private theorem d65 : Continuous (fun q => v65 (f q)) :=
  (d47 cz ca cp cr cu cv D).add (d64 cz ca cp cr cu cv D)
private theorem d68 : Continuous (fun q => v68 (f q)) :=
  (d62 cz ca cp cr cu cv D).inv₀
      (fun q => (inv_sound (c62 (D q)) (by decide +kernel : reciprocal b62 b68)).2)
private theorem d70 : Continuous (fun q => v70 (f q)) :=
  (d65 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d71 : Continuous (fun q => v71 (f q)) :=
  (d64 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d72 : Continuous (fun q => v72 (f q)) :=
  (d63 cz ca cp cr cu cv D).mul (d68 cz ca cp cr cu cv D)
private theorem d73 : Continuous (fun q => v73 (f q)) :=
  (d1 cz ca cp cr cu cv D).add (d72 cz ca cp cr cu cv D)
private theorem d74 : Continuous (fun q => v74 (f q)) :=
  (d1 cz ca cp cr cu cv D).mul (d73 cz ca cp cr cu cv D)
private theorem d75 : Continuous (fun q => v75 (f q)) :=
  (d71 cz ca cp cr cu cv D).add (d74 cz ca cp cr cu cv D)
private theorem d76 : Continuous (fun q => v76 (f q)) :=
  (d1 cz ca cp cr cu cv D).mul (d75 cz ca cp cr cu cv D)
private theorem d77 : Continuous (fun q => v77 (f q)) :=
  (d70 cz ca cp cr cu cv D).add (d76 cz ca cp cr cu cv D)
private theorem d82 : Continuous (fun q => v82 (f q)) :=
  continuous_const
private theorem d88 : Continuous (fun q => v88 (f q)) :=
  continuous_const
private theorem d91 : Continuous (fun q => v91 (f q)) :=
  continuous_const
private theorem d98 : Continuous (fun q => v98 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d2 cz ca cp cr cu cv D)
private theorem d99 : Continuous (fun q => v99 (f q)) :=
  (d2 cz ca cp cr cu cv D).neg
private theorem d100 : Continuous (fun q => v100 (f q)) :=
  (d73 cz ca cp cr cu cv D).add (d99 cz ca cp cr cu cv D)
private theorem d101 : Continuous (fun q => v101 (f q)) :=
  (d98 cz ca cp cr cu cv D).mul (d100 cz ca cp cr cu cv D)
private theorem d102 : Continuous (fun q => v102 (f q)) :=
  (d2 cz ca cp cr cu cv D).add (d82 cz ca cp cr cu cv D)
private theorem d103 : Continuous (fun q => v103 (f q)) :=
  (d77 cz ca cp cr cu cv D).mul (d102 cz ca cp cr cu cv D)
private theorem d104 : Continuous (fun q => v104 (f q)) :=
  (d103 cz ca cp cr cu cv D).neg
private theorem d105 : Continuous (fun q => v105 (f q)) :=
  (d101 cz ca cp cr cu cv D).add (d104 cz ca cp cr cu cv D)
private theorem d106 : Continuous (fun q => v106 (f q)) :=
  continuous_const
private theorem d107 : Continuous (fun q => v107 (f q)) :=
  (d105 cz ca cp cr cu cv D).mul (d106 cz ca cp cr cu cv D)
private theorem d108 : Continuous (fun q => v108 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d98 cz ca cp cr cu cv D)
private theorem d109 : Continuous (fun q => v109 (f q)) :=
  (d107 cz ca cp cr cu cv D).inv₀
      (fun q => (inv_sound (c107 (D q)) (by decide +kernel : reciprocal b107 b109)).2)
private theorem d110 : Continuous (fun q => v110 (f q)) :=
  (d108 cz ca cp cr cu cv D).mul (d109 cz ca cp cr cu cv D)
private theorem d111 : Continuous (fun q => v111 (f q)) :=
  continuous_const
private theorem d112 : Continuous (fun q => v112 (f q)) :=
  (d110 cz ca cp cr cu cv D).neg
private theorem d113 : Continuous (fun q => v113 (f q)) :=
  (d111 cz ca cp cr cu cv D).add (d112 cz ca cp cr cu cv D)
private theorem d114 : Continuous (fun q => v114 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d102 cz ca cp cr cu cv D)
private theorem d115 : Continuous (fun q => v115 (f q)) :=
  (d77 cz ca cp cr cu cv D).mul (d114 cz ca cp cr cu cv D)
private theorem d116 : Continuous (fun q => v116 (f q)) :=
  (d109 cz ca cp cr cu cv D).mul (d115 cz ca cp cr cu cv D)
private theorem d117 : Continuous (fun q => v117 (f q)) :=
  (d116 cz ca cp cr cu cv D).neg
private theorem d120 : Continuous (fun q => v120 (f q)) :=
  continuous_const
private theorem d121 : Continuous (fun q => v121 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d120 cz ca cp cr cu cv D)
private theorem d122 : Continuous (fun q => v122 (f q)) :=
  continuous_const
private theorem d123 : Continuous (fun q => v123 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d122 cz ca cp cr cu cv D)
private theorem d124 : Continuous (fun q => v124 (f q)) :=
  (d82 cz ca cp cr cu cv D).add (d123 cz ca cp cr cu cv D)
private theorem d125 : Continuous (fun q => v125 (f q)) :=
  (d117 cz ca cp cr cu cv D).mul (d121 cz ca cp cr cu cv D)
private theorem d126 : Continuous (fun q => v126 (f q)) :=
  (d113 cz ca cp cr cu cv D).mul (d121 cz ca cp cr cu cv D)
private theorem d127 : Continuous (fun q => v127 (f q)) :=
  (d117 cz ca cp cr cu cv D).mul (d124 cz ca cp cr cu cv D)
private theorem d128 : Continuous (fun q => v128 (f q)) :=
  (d126 cz ca cp cr cu cv D).add (d127 cz ca cp cr cu cv D)
private theorem d129 : Continuous (fun q => v129 (f q)) :=
  (d113 cz ca cp cr cu cv D).mul (d124 cz ca cp cr cu cv D)
private theorem d130 : Continuous (fun q => v130 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d99 cz ca cp cr cu cv D)
private theorem d131 : Continuous (fun q => v131 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d32 cz ca cp cr cu cv D)
private theorem d132 : Continuous (fun q => v132 (f q)) :=
  (d128 cz ca cp cr cu cv D).add (d130 cz ca cp cr cu cv D)
private theorem d133 : Continuous (fun q => v133 (f q)) :=
  (d129 cz ca cp cr cu cv D).add (d131 cz ca cp cr cu cv D)
private theorem d134 : Continuous (fun q => v134 (f q)) :=
  (d2 cz ca cp cr cu cv D).mul (d88 cz ca cp cr cu cv D)
private theorem d135 : Continuous (fun q => v135 (f q)) :=
  (d91 cz ca cp cr cu cv D).add (d134 cz ca cp cr cu cv D)
private theorem d136 : Continuous (fun q => v136 (f q)) :=
  continuous_const
private theorem d137 : Continuous (fun q => v137 (f q)) :=
  (d135 cz ca cp cr cu cv D).mul (d136 cz ca cp cr cu cv D)
private theorem d138 : Continuous (fun q => v138 (f q)) :=
  (d137 cz ca cp cr cu cv D).inv₀
      (fun q => (inv_sound (c137 (D q)) (by decide +kernel : reciprocal b137 b138)).2)
private theorem d139 : Continuous (fun q => v139 (f q)) :=
  (d125 cz ca cp cr cu cv D).mul (d138 cz ca cp cr cu cv D)
private theorem d140 : Continuous (fun q => v140 (f q)) :=
  (d132 cz ca cp cr cu cv D).mul (d138 cz ca cp cr cu cv D)
private theorem d141 : Continuous (fun q => v141 (f q)) :=
  (d133 cz ca cp cr cu cv D).mul (d138 cz ca cp cr cu cv D)
private theorem d142 : Continuous (fun q => v142 (f q)) :=
  (d32 cz ca cp cr cu cv D).add (d117 cz ca cp cr cu cv D)
private theorem d143 : Continuous (fun q => v143 (f q)) :=
  (d16 cz ca cp cr cu cv D).add (d113 cz ca cp cr cu cv D)
private theorem d144 : Continuous (fun q => v144 (f q)) :=
  (d139 cz ca cp cr cu cv D).mul (d142 cz ca cp cr cu cv D)
private theorem d145 : Continuous (fun q => v145 (f q)) :=
  (d139 cz ca cp cr cu cv D).mul (d143 cz ca cp cr cu cv D)
private theorem d146 : Continuous (fun q => v146 (f q)) :=
  (d140 cz ca cp cr cu cv D).mul (d142 cz ca cp cr cu cv D)
private theorem d147 : Continuous (fun q => v147 (f q)) :=
  (d145 cz ca cp cr cu cv D).add (d146 cz ca cp cr cu cv D)
private theorem d148 : Continuous (fun q => v148 (f q)) :=
  (d140 cz ca cp cr cu cv D).mul (d143 cz ca cp cr cu cv D)
private theorem d149 : Continuous (fun q => v149 (f q)) :=
  (d141 cz ca cp cr cu cv D).mul (d142 cz ca cp cr cu cv D)
private theorem d150 : Continuous (fun q => v150 (f q)) :=
  (d148 cz ca cp cr cu cv D).add (d149 cz ca cp cr cu cv D)
private theorem d151 : Continuous (fun q => v151 (f q)) :=
  (d141 cz ca cp cr cu cv D).mul (d143 cz ca cp cr cu cv D)
private theorem d152 : Continuous (fun q => v152 (f q)) :=
  (d117 cz ca cp cr cu cv D).mul (d117 cz ca cp cr cu cv D)
private theorem d153 : Continuous (fun q => v153 (f q)) :=
  (d113 cz ca cp cr cu cv D).mul (d117 cz ca cp cr cu cv D)
private theorem d154 : Continuous (fun q => v154 (f q)) :=
  (d153 cz ca cp cr cu cv D).add (d153 cz ca cp cr cu cv D)
private theorem d155 : Continuous (fun q => v155 (f q)) :=
  (d113 cz ca cp cr cu cv D).mul (d113 cz ca cp cr cu cv D)
private theorem d156 : Continuous (fun q => v156 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d152 cz ca cp cr cu cv D)
private theorem d157 : Continuous (fun q => v157 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d154 cz ca cp cr cu cv D)
private theorem d158 : Continuous (fun q => v158 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d155 cz ca cp cr cu cv D)
private theorem d159 : Continuous (fun q => v159 (f q)) :=
  (d152 cz ca cp cr cu cv D).add (d157 cz ca cp cr cu cv D)
private theorem d160 : Continuous (fun q => v160 (f q)) :=
  (d154 cz ca cp cr cu cv D).add (d158 cz ca cp cr cu cv D)
private theorem d161 : Continuous (fun q => v161 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d156 cz ca cp cr cu cv D)
private theorem d162 : Continuous (fun q => v162 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d159 cz ca cp cr cu cv D)
private theorem d163 : Continuous (fun q => v163 (f q)) :=
  (d32 cz ca cp cr cu cv D).mul (d160 cz ca cp cr cu cv D)
private theorem d164 : Continuous (fun q => v164 (f q)) :=
  (d144 cz ca cp cr cu cv D).add (d161 cz ca cp cr cu cv D)
private theorem d165 : Continuous (fun q => v165 (f q)) :=
  (d147 cz ca cp cr cu cv D).add (d162 cz ca cp cr cu cv D)
private theorem d166 : Continuous (fun q => v166 (f q)) :=
  (d150 cz ca cp cr cu cv D).add (d163 cz ca cp cr cu cv D)
private theorem d167 : Continuous (fun q => v167 (f q)) :=
  (d151 cz ca cp cr cu cv D).add (d158 cz ca cp cr cu cv D)
theorem continuity : Continuous (fun q => (F (f q)).eval (f q).u) := by
  simp only [F,quartic_eval]
  exact (((((d164 cz ca cp cr cu cv D)).add ((d165 cz ca cp cr cu cv D).mul cu)).add ((d166 cz ca cp cr cu cv D).mul (cu.pow 2))).add ((d167 cz ca cp cr cu cv D).mul (cu.pow 3))).add ((d4 cz ca cp cr cu cv D).mul (cu.pow 4))
end Flow
end FullFSlope
namespace LeftQLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b37 : Box := ⟨216069185530773690655636326487178210269484934722788540187098179961822523952920368420260,216069185530773690655636326487178210269484934722788540187098179961822523952920368420300⟩
def b38 : Box := ⟨81727226720370757111612510919864019536490582882300602657622915259821349005757189216644,81727226720370757111612510919864019536490582882300602657622915259821349005757189216672⟩
def b39 : Box := ⟨-81727226720370757111612510919864019536490582882300602657622915259821349005757189216672,-81727226720370757111612510919864019536490582882300602657622915259821349005757189216644⟩
def b40 : Box := ⟨134341958810402933544023815567314190732994351840487937529475264702001174947163179203588,134341958810402933544023815567314190732994351840487937529475264702001174947163179203656⟩
def b41 : Box := ⟨60507919771864265228218049878690718171633144297997099477286773159352545365819031709066,60507919771864265228218049878690718171633144297997099477286773159352545365819031709098⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b66 : Box := ⟨4965800225083630453380922687225766260867776530260812533810415050961029840091933476806,4965800225083630453380922687225766260867776530260812533810415050961029840091933477109⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b69 : Box := ⟨18786667253257828037657233914908984455156514527590152067989124827039942943921752602936,18786667253257828037657233914908984455156514527590152067989124827039942943921752604108⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b754 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479909506870845095⟩
def b755 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b756 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285536592242872941⟩
def b757 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722820932198867969,-176244465196834045158198525367480816016114497637272338676624136933268722820932198867523⟩
def b758 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753153576429975654,357695250592235131730890874179252068561500234308290866090478675001679753153576429977562⟩
def b759 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141365516139340501,170779002730056198679850427039661094354814160830562196450696096165078141365516139341413⟩
def b760 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950595422275117772,-39348523785262328512565512184607836733147113705383847456547913200361950595422275115555⟩
def b761 : Box := ⟨-18786667253257828037657233914908984455156514527590152067989124827039942944273841133939,-18786667253257828037657233914908984455156514527590152067989124827039942944273841132879⟩
def b762 : Box := ⟨-352088531003,-352088528771⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (Q x).eval x.u<0 := by
  rw [evalQ]
  exact negative_of_box (c762 h) (by decide +kernel)
end LeftQLow
namespace LeftQHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b37 : Box := ⟨216069185530773690655636326487178210269484934722788540187098179961822523952920368420260,216069185530773690655636326487178210269484934722788540187098179961822523952920368420300⟩
def b38 : Box := ⟨81727226720370757111612510919864019536490582882300602657622915259821349005757189216644,81727226720370757111612510919864019536490582882300602657622915259821349005757189216672⟩
def b39 : Box := ⟨-81727226720370757111612510919864019536490582882300602657622915259821349005757189216672,-81727226720370757111612510919864019536490582882300602657622915259821349005757189216644⟩
def b40 : Box := ⟨134341958810402933544023815567314190732994351840487937529475264702001174947163179203588,134341958810402933544023815567314190732994351840487937529475264702001174947163179203656⟩
def b41 : Box := ⟨60507919771864265228218049878690718171633144297997099477286773159352545365819031709066,60507919771864265228218049878690718171633144297997099477286773159352545365819031709098⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b66 : Box := ⟨4965800225083630453380922687225766260867776530260812533810415050961029840091933476806,4965800225083630453380922687225766260867776530260812533810415050961029840091933477109⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b69 : Box := ⟨18786667253257828037657233914908984455156514527590152067989124827039942943921752602936,18786667253257828037657233914908984455156514527590152067989124827039942943921752604108⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b754 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479910308700258123,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b755 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b756 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285535790413460845,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b757 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823509265317123,-176244465196834045158198525367480816016114497637272338676624136933268722823509265316677⟩
def b758 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150999363526500,357695250592235131730890874179252068561500234308290866090478675001679753150999363528408⟩
def b759 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141367153843386241,170779002730056198679850427039661094354814160830562196450696096165078141367153843387153⟩
def b760 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950593784571072032,-39348523785262328512565512184607836733147113705383847456547913200361950593784571069815⟩
def b761 : Box := ⟨-18786667253257828037657233914908984455156514527590152067989124827039942943807439254251,-18786667253257828037657233914908984455156514527590152067989124827039942943807439253191⟩
def b762 : Box := ⟨114313348685,114313350917⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(Q x).eval x.u := by
  rw [evalQ]
  exact positive_of_box (c762 h) (by decide +kernel)
end LeftQHigh
namespace LeftQSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b754 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b755 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b763 : Box := ⟨95488549231390593537727489280634301670803475764054774247358835120686959819013741690190,95488549231390593537727489280634301670803475764054774247358835120686959820617400516246⟩
def b764 : Box := ⟨509851288377192335115617232508586936406729454209971349888821859734027227060325730363033,509851288377192335115617232508586936406729454209971349888821859734027227068888301742500⟩
def b765 : Box := ⟨299723761861873807923201293284318005318768179674025305981577850368587135099387315904760,299723761861873807923201293284318005318768179674025305981577850368587135107949887285532⟩
def b766 : Box := ⟨22795157585789262779685890488458652638979202043208513484980439088947113438013211707732,22795157585789262779685890488458652638979202043208513484980439088947113438778866981544⟩
def b767 : Box := ⟨22795157585789262779685890488458652638979202043208513484980439088947113438013211707732,22795157585789262779685890488458652638979202043208513484980439088947113438778866981544⟩
def b768 : Box := ⟨45590315171578525559371780976917305277958404086417026969960878177894226876026423415464,45590315171578525559371780976917305277958404086417026969960878177894226877557733963088⟩
def b769 : Box := ⟨22795157585789262779685890488458652638979202043208513484980439088947113438013211707732,22795157585789262779685890488458652638979202043208513484980439088947113438778866981544⟩
def b770 : Box := ⟨68385472757367788339057671465375957916937606129625540454941317266841340314039635123196,68385472757367788339057671465375957916937606129625540454941317266841340316336600944632⟩
def b771 : Box := ⟨-285090072286139078126480384181442571982064615844850647181492049030078846542570311078839,-285090072286139078126480384181442571982064615844850647181492049030078846532994561643882⟩
def b772 : Box := ⟨14633689575734729796720909102875433336703563829174658800085801338508288556817004825921,14633689575734729796720909102875433336703563829174658800085801338508288574955325641650⟩
def b773 : Box := ⟨10883382636839723830868605512515150145470972340526737233449182641424143346351461373828,10883382636839723830868605512515150145470972340526737233449182641424143346899796208636⟩
def b774 : Box := ⟨10883382636839723830868605512515150145470972340526737233449182641424143346351461373828,10883382636839723830868605512515150145470972340526737233449182641424143346899796208636⟩
def b775 : Box := ⟨21766765273679447661737211025030300290941944681053474466898365282848286692702922747656,21766765273679447661737211025030300290941944681053474466898365282848286693799592417272⟩
def b776 : Box := ⟨10883382636839723830868605512515150145470972340526737233449182641424143346351461373828,10883382636839723830868605512515150145470972340526737233449182641424143346899796208636⟩
def b777 : Box := ⟨32650147910519171492605816537545450436412917021580211700347547924272430039054384121484,32650147910519171492605816537545450436412917021580211700347547924272430040699388625908⟩
def b778 : Box := ⟨10883382636839723830868605512515150145470972340526737233449182641424143346351461373828,10883382636839723830868605512515150145470972340526737233449182641424143346899796208636⟩
def b779 : Box := ⟨43533530547358895323474422050060600581883889362106948933796730565696573385405845495312,43533530547358895323474422050060600581883889362106948933796730565696573387599184834544⟩
def b780 : Box := ⟨58167220123093625120195331152936033918587453191281607733882531904204861942222850321233,58167220123093625120195331152936033918587453191281607733882531904204861962554510476194⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c764 {x : Inputs} (h : Domain x) : b764.covers (v764 x) :=
  mul_sound (c:=b764) (c71 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c765 {x : Inputs} (h : Domain x) : b765.covers (v765 x) :=
  add_exact (c:=b765) (c70 (x:=x) h) (c764 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c771 {x : Inputs} (h : Domain x) : b771.covers (v771 x) :=
  mul_sound (c:=b771) (c72 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c772 {x : Inputs} (h : Domain x) : b772.covers (v772 x) :=
  add_exact (c:=b772) (c765 (x:=x) h) (c771 (x:=x) h) (by decide +kernel)
private theorem c773 {x : Inputs} (h : Domain x) : b773.covers (v773 x) :=
  mul_sound (c:=b773) (c755 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c774 {x : Inputs} (h : Domain x) : b774.covers (v774 x) :=
  mul_sound (c:=b774) (c754 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c775 {x : Inputs} (h : Domain x) : b775.covers (v775 x) :=
  add_exact (c:=b775) (c773 (x:=x) h) (c774 (x:=x) h) (by decide +kernel)
private theorem c776 {x : Inputs} (h : Domain x) : b776.covers (v776 x) :=
  mul_sound (c:=b776) (c755 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c777 {x : Inputs} (h : Domain x) : b777.covers (v777 x) :=
  add_exact (c:=b777) (c775 (x:=x) h) (c776 (x:=x) h) (by decide +kernel)
private theorem c778 {x : Inputs} (h : Domain x) : b778.covers (v778 x) :=
  mul_sound (c:=b778) (c754 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c779 {x : Inputs} (h : Domain x) : b779.covers (v779 x) :=
  add_exact (c:=b779) (c777 (x:=x) h) (c778 (x:=x) h) (by decide +kernel)
private theorem c780 {x : Inputs} (h : Domain x) : b780.covers (v780 x) :=
  add_exact (c:=b780) (c772 (x:=x) h) (c779 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeQ x := by
  rw [slopeQ_eq]
  exact positive_of_box (c780 h) (by decide +kernel)
end LeftQSlope
namespace LeftPLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613089609661470530598324023348454627108931218803257555331342519981297,354136714067360956613089609661470530598324023348454627108931218803257555371519095706986⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075512411369001405849745196542872050010078518903699215337564,2146171503553410790385345245075512411369001405849745196542872050010078518923755545686802⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661470530598324023348454627108931218803257555371519095706986,-354136714067360956613089609661470530598324023348454627108931218803257555331342519981297⟩
def b86 : Box := ⟨354136714067360956613089609661470530598324023348454627108931218803257555331342519981297,354136714067360956613089609661470530598324023348454627108931218803257555371519095706986⟩
def b87 : Box := ⟨2500308217620771746998434854736982941967325429198199823651803268813336074235041735318861,2500308217620771746998434854736982941967325429198199823651803268813336074295274641393788⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368491470983662714599099911825901634406668037117520867659430,1250154108810385873499217427368491470983662714599099911825901634406668037147637320696894⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619,-1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739⟩
def b93 : Box := ⟨1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739,1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619⟩
def b94 : Box := ⟨1465123104185989486000623413703667692359056082690852647622702076201072609757987776269333,1465123104185989486000623413703667692359056082690852647622702076201072609763735986236086⟩
def b95 : Box := ⟨39348523785262328512565512184607836733147113705383847456547913200361950592371391109033,39348523785262328512565512184607836733147113705383847456547913200361950596835455078554⟩
def b96 : Box := ⟨1504471627971251814513188925888275529092203196396236495079249989401434560350359167378366,1504471627971251814513188925888275529092203196396236495079249989401434560360571441314640⟩
def b97 : Box := ⟨752235813985625907256594462944137764546101598198118247539624994700717280175179583689183,752235813985625907256594462944137764546101598198118247539624994700717280180285720657320⟩
def b754 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b755 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b781 : Box := ⟨563866001303127261356767583918477980073205252364198649677300830192746998555033467529691,563866001303127261356767583918477980073205252364198649677300830192746998560139604497828⟩
def b782 : Box := ⟨-1062153330434996195921835489902442746283240476604501031172779058532057822413552518897122,-1062153330434996195921835489902442746283240476604501031172779058532057822403934098254929⟩
def b783 : Box := ⟨188000778375389677577381937466048724700422237994598880653122575874610214703968348762308,188000778375389677577381937466048724700422237994598880653122575874610214743703222441965⟩
def b784 : Box := ⟨-354136714067360956613089609661470530598324023348454627108931218803016390854191802297739,-354136714067360956613089609661470530598324023348454627108931218803016390779343295177741⟩
def b785 : Box := ⟨241164477150717683558,241164592175800529245⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(P x).eval x.u := by
  rw [evalP]
  exact positive_of_box (c785 h) (by decide +kernel)
end LeftPLow
namespace LeftPHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613089609661470530598324023348454627108931218803257555331342519981297,354136714067360956613089609661470530598324023348454627108931218803257555371519095706986⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075512411369001405849745196542872050010078518903699215337564,2146171503553410790385345245075512411369001405849745196542872050010078518923755545686802⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661470530598324023348454627108931218803257555371519095706986,-354136714067360956613089609661470530598324023348454627108931218803257555331342519981297⟩
def b86 : Box := ⟨354136714067360956613089609661470530598324023348454627108931218803257555331342519981297,354136714067360956613089609661470530598324023348454627108931218803257555371519095706986⟩
def b87 : Box := ⟨2500308217620771746998434854736982941967325429198199823651803268813336074235041735318861,2500308217620771746998434854736982941967325429198199823651803268813336074295274641393788⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368491470983662714599099911825901634406668037117520867659430,1250154108810385873499217427368491470983662714599099911825901634406668037147637320696894⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619,-1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739⟩
def b93 : Box := ⟨1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739,1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619⟩
def b94 : Box := ⟨1465123104185989486000623413703667692359056082690852647622702076201072609757987776269333,1465123104185989486000623413703667692359056082690852647622702076201072609763735986236086⟩
def b95 : Box := ⟨39348523785262328512565512184607836733147113705383847456547913200361950592371391109033,39348523785262328512565512184607836733147113705383847456547913200361950596835455078554⟩
def b96 : Box := ⟨1504471627971251814513188925888275529092203196396236495079249989401434560350359167378366,1504471627971251814513188925888275529092203196396236495079249989401434560360571441314640⟩
def b97 : Box := ⟨752235813985625907256594462944137764546101598198118247539624994700717280175179583689183,752235813985625907256594462944137764546101598198118247539624994700717280180285720657320⟩
def b754 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b755 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b781 : Box := ⟨563866001303127261356767583918477980073205252364198649677300830192831076462892956553947,563866001303127261356767583918477980073205252364198649677300830192831076467999093522084⟩
def b782 : Box := ⟨-1062153330434996195921835489902442746283240476604501031172779058531742113074068173659309,-1062153330434996195921835489902442746283240476604501031172779058531742113064449753017116⟩
def b783 : Box := ⟨188000778375389677577381937466048724700422237994598880653122575874925924043452694000121,188000778375389677577381937466048724700422237994598880653122575874925924083187567679778⟩
def b784 : Box := ⟨-354136714067360956613089609661470530598324023348454627108931218803453024824382034858945,-354136714067360956613089609661470530598324023348454627108931218803453024749533527738947⟩
def b785 : Box := ⟨-195469493039514877648,-195469378014432031961⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (P x).eval x.u<0 := by
  rw [evalP]
  exact negative_of_box (c785 h) (by decide +kernel)
end LeftPHigh
namespace LeftPSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075512411369001405849745196542872050010078518903699215337564,2146171503553410790385345245075512411369001405849745196542872050010078518923755545686802⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661470530598324023348454627108931218803257555371519095706986,-354136714067360956613089609661470530598324023348454627108931218803257555331342519981297⟩
def b86 : Box := ⟨354136714067360956613089609661470530598324023348454627108931218803257555331342519981297,354136714067360956613089609661470530598324023348454627108931218803257555371519095706986⟩
def b87 : Box := ⟨2500308217620771746998434854736982941967325429198199823651803268813336074235041735318861,2500308217620771746998434854736982941967325429198199823651803268813336074295274641393788⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368491470983662714599099911825901634406668037117520867659430,1250154108810385873499217427368491470983662714599099911825901634406668037147637320696894⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619,-1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739⟩
def b93 : Box := ⟨1107427853593754354269732539524415623797555848382561781532223401199392856607371240379739,1107427853593754354269732539524415623797555848382561781532223401199392856609776728621619⟩
def b94 : Box := ⟨1465123104185989486000623413703667692359056082690852647622702076201072609757987776269333,1465123104185989486000623413703667692359056082690852647622702076201072609763735986236086⟩
def b95 : Box := ⟨39348523785262328512565512184607836733147113705383847456547913200361950592371391109033,39348523785262328512565512184607836733147113705383847456547913200361950596835455078554⟩
def b96 : Box := ⟨1504471627971251814513188925888275529092203196396236495079249989401434560350359167378366,1504471627971251814513188925888275529092203196396236495079249989401434560360571441314640⟩
def b97 : Box := ⟨752235813985625907256594462944137764546101598198118247539624994700717280175179583689183,752235813985625907256594462944137764546101598198118247539624994700717280180285720657320⟩
def b754 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b755 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b763 : Box := ⟨-376739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-376739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b766 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b767 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b768 : Box := ⟨709663726600792554052286434486356614062237320099835896317252662529080232790397529314922,709663726600792554052286434486356614062237320099835896317252662529713742380566662442098⟩
def b769 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b770 : Box := ⟨1064495589901188831078429651729534921093355980149753844475878993793620349185596293972383,1064495589901188831078429651729534921093355980149753844475878993794570613570849993663147⟩
def b786 : Box := ⟨-2833970387470784945895957414291242106628718273308837958662810779593829387207671700236339,-2833970387470784945895957414291242106628718273308837958662810779592564458919297035349155⟩
def b787 : Box := ⟨-1583816278660399072396739986922750635645055558709738046836909145187161350090150832576909,-1583816278660399072396739986922750635645055558709738046836909145185896421771659714652261⟩
def b788 : Box := ⟨-519320688759210241318310335193215714551699578559984202361030151393541000904554538604526,-519320688759210241318310335193215714551699578559984202361030151391325808200809720989114⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c786 {x : Inputs} (h : Domain x) : b786.covers (v786 x) :=
  mul_sound (c:=b786) (c97 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c787 {x : Inputs} (h : Domain x) : b787.covers (v787 x) :=
  add_exact (c:=b787) (c90 (x:=x) h) (c786 (x:=x) h) (by decide +kernel)
private theorem c788 {x : Inputs} (h : Domain x) : b788.covers (v788 x) :=
  add_exact (c:=b788) (c770 (x:=x) h) (c787 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : slopeP x<0 := by
  rw [slopeP_eq]
  exact negative_of_box (c788 h) (by decide +kernel)
end LeftPSlope
namespace LeftFLow

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b99 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b100 : Box := ⟨-180772805182086138856750634149145423459622270293600995981750302558578081824305615738637,-180772805182086138856750634149145423459622270293600995981750302558494003915644297300421⟩
def b101 : Box := ⟨-641439512967991565412884835649796444421641285729586262723376202764457033730074737253698,-641439512967991565412884835649796444421641285729586262723376202763586091991524636096489⟩
def b102 : Box := ⟨411630187317501354100173120974340215527103654166080402137675835492029718379853883840508,411630187317501354100173120974340215527103654166080402137675835492113796287713372864764⟩
def b103 : Box := ⟨-161970402163946897133464326115360450996218098623591590048174301436592527948365750783974,-161970402163946897133464326115360450996218098623591590048174301436559444514418073920847⟩
def b104 : Box := ⟨161970402163946897133464326115360450996218098623591590048174301436559444514418073920847,161970402163946897133464326115360450996218098623591590048174301436592527948365750783974⟩
def b105 : Box := ⟨-479469110804044668279420509534435993425423187105994672675201901327897589215656663332851,-479469110804044668279420509534435993425423187105994672675201901326993564043158885312515⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114413231921105078245271936072102422815934771070587879959994212,-5753629329648536019353046114413231921105078245271936072102422815923922768517906623750180⟩
def b108 : Box := ⟨-668396116236776124535474520830151618783981698874688114016673509814396145253220529105314,-668396116236776124535474520830151618783981698874688114016673509813501139631975083409133⟩
def b109 : Box := ⟨-1738033409359524406580236750550037674906156392226919441311096373657313065187518593555,-1738033409359524406580236750550037674906156392226919441311096373654036053348177616210⟩
def b110 : Box := ⟨11616947807056689759467612049651606856808274160621580664248746317568807664193531930429,11616947807056689759467612049651606856808274160621580664248746317606266580769197976373⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049651606856808274160621580664248746317606266580769197976373,-11616947807056689759467612049651606856808274160621580664248746317568807664193531930429⟩
def b113 : Box := ⟨13383052192943310240532387950348393143191725839378419335751253682393733419230802023627,13383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b114 : Box := ⟨-775387012794595598372818056910780399806259414953599639015318655783123195928135649017698,-775387012794595598372818056910780399806259414953599639015318655782618728480978714872161⟩
def b115 : Box := ⟨305103343157316503437581606383162335758189097509499324436821432044094987770159934709765,305103343157316503437581606383162335758189097509499324436821432044293488298207158872759⟩
def b116 : Box := ⟨-5302798037146997241558607309257716798819719534480754663632836996977661946873807819517,-5302798037146997241558607309257716798819719534480754663632836996964213668701101598929⟩
def b117 : Box := ⟨5302798037146997241558607309257716798819719534480754663632836996964213668701101598929,5302798037146997241558607309257716798819719534480754663632836996977661946873807819517⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051319568945792691667839195724648329015772407424573254270472,376739625364997291799653758051319568945792691667839195724648329015940563240292232318984⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-1506958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b124 : Box := ⟨-906958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-906958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b125 : Box := ⟨19977741459010027331799978737571327928563610243922173715097465212508780843461396547206,19977741459010027331799978737571327928563610243922173715097465212568362799562587155929⟩
def b126 : Box := ⟨50419260694096681527145571714197238362793323308373306001837171271991559797385938595197,50419260694096681527145571714197238362793323308373306001837171272155186759942030132290⟩
def b127 : Box := ⟨-48094177613158125877848271094739010921336123768804166878592838868407479517007501706614,-48094177613158125877848271094739010921336123768804166878592838868249841361638976595251⟩
def b128 : Box := ⟨2325083080938555649297300619458227441457199539569139123244332403584080280378436888583,2325083080938555649297300619458227441457199539569139123244332403905345398303053537039⟩
def b129 : Box := ⟨-121378729618726864665387959154698594592022938197222707992841162994033593024929312111731,-121378729618726864665387959154698594592022938197222707992841162993603838674158942239028⟩
def b130 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b131 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b132 : Box := ⟨-186044729601560090250529578406201557031439146294350458739079832104386201339767679270909,-186044729601560090250529578406201557031439146294350458739079832103980858313983573598197⟩
def b133 : Box := ⟨66991083063771781234438919870961189880873407636696889869483001513852610687357315023505,66991083063771781234438919870961189880873407636696889869483001514366442945987173920464⟩
def b134 : Box := ⟨-376739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-376739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b135 : Box := ⟨-76739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-76739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513195689457926916678391957246483290159405632402922323189840,-767396253649972917996537580513195689457926916678391957246483290157724074245732542704720⟩
def b138 : Box := ⟨-13031077428951366770441686684326093240319497224041557361160415751641982493906184825353,-13031077428951366770441686684326093240319497224041557361160415751613428126532872621465⟩
def b139 : Box := ⟨-2603314958079315137616591290236659983090890101115293965871659371878770341783833568657,-2603314958079315137616591290236659983090890101115293965871659371865301653261507382773⟩
def b140 : Box := ⟨24243632766862498992080519439920217870582456211837725314813253376959575220596189498225,24243632766862498992080519439920217870582456211837725314813253377065519679708085397597⟩
def b141 : Box := ⟨-8729659904533226333302223178631890600155873201483952991795860103867568625986779355444,-8729659904533226333302223178631890600155873201483952991795860103781481866544402674239⟩
def b142 : Box := ⟨-94697201962853002758441392690742283201180280465519245336367163003035786331298898401071,-94697201962853002758441392690742283201180280465519245336367163003022338053126192180483⟩
def b143 : Box := ⟨113383052192943310240532387950348393143191725839378419335751253682393733419230802023627,113383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b144 : Box := ⟨2465266423581531040418555631228855142149261034489480393252207569651125796705476228103,2465266423581531040418555631228855142149261034489480393252207569664230368914485234730⟩
def b145 : Box := ⟨-2951717957665770139832849949621797382570102367125222200572351010697912384032971336557,-2951717957665770139832849949621797382570102367125222200572351010681666000317648505971⟩
def b146 : Box := ⟨-22958041884368188137618442329153421227265755406619583326536974663521686839412899253232,-22958041884368188137618442329153421227265755406619583326536974663418100049825597950050⟩
def b147 : Box := ⟨-25909759842033958277451292278775218609835857773744805527109325674219599223445870589789,-25909759842033958277451292278775218609835857773744805527109325674099766050143246456021⟩
def b148 : Box := ⟨27488170793517213583633008762519129732207614975007512439701547646635629972591306224707,27488170793517213583633008762519129732207614975007512439701547646764834436134728498381⟩
def b149 : Box := ⟨8266743670466029974029994215699737145005418122668283383150288457217941274008296606289,8266743670466029974029994215699737145005418122668283383150288457300637015408212308107⟩
def b150 : Box := ⟨35754914463983243557663002978218866877213033097675795822851836103853571246599602830996,35754914463983243557663002978218866877213033097675795822851836104065471451542940806488⟩
def b151 : Box := ⟨-9897954845823353163312659389367064249398842855042645626742352983631988640137744735469,-9897954845823353163312659389367064249398842855042645626742352983531110808727002760194⟩
def b152 : Box := ⟨281196670227700467369844035089971846836049437093980474011185309977653724963095493292,281196670227700467369844035089971846836049437093980474011185309979079995025040160359⟩
def b153 : Box := ⟨709676228997756025517746817079508687182827198610604524444373808674484459103690732247,709676228997756025517746817079508687182827198610604524444373808678270619883507158911⟩
def b154 : Box := ⟨1419352457995512051035493634159017374365654397221209048888747617348968918207381464494,1419352457995512051035493634159017374365654397221209048888747617356541239767014317822⟩
def b155 : Box := ⟨1791060859990447452294758778217021716480555313106260352754756920460717853428697363156,1791060859990447452294758778217021716480555313106260352754756920470744146141162322949⟩
def b156 : Box := ⟨-281196670227700467369844035089971846836049437093980474011185309979079995025040160359,-281196670227700467369844035089971846836049437093980474011185309977653724963095493292⟩
def b157 : Box := ⟨-1419352457995512051035493634159017374365654397221209048888747617356541239767014317822,-1419352457995512051035493634159017374365654397221209048888747617348968918207381464494⟩
def b158 : Box := ⟨-1791060859990447452294758778217021716480555313106260352754756920470744146141162322949,-1791060859990447452294758778217021716480555313106260352754756920460717853428697363156⟩
def b159 : Box := ⟨-1138155787767811583665649599069045527529604960127228574877562307378887514803918824530,-1138155787767811583665649599069045527529604960127228574877562307369888923182341304135⟩
def b160 : Box := ⟨-371708401994935401259265144058004342114900915885051303866009303121775227933780858455,-371708401994935401259265144058004342114900915885051303866009303104176613661683045334⟩
def b161 : Box := ⟨281196670227700467369844035089971846836049437093980474011185309977653724963095493292,281196670227700467369844035089971846836049437093980474011185309979079995025040160359⟩
def b162 : Box := ⟨1138155787767811583665649599069045527529604960127228574877562307369888923182341304135,1138155787767811583665649599069045527529604960127228574877562307378887514803918824530⟩
def b163 : Box := ⟨371708401994935401259265144058004342114900915885051303866009303104176613661683045334,371708401994935401259265144058004342114900915885051303866009303121775227933780858455⟩
def b164 : Box := ⟨2746463093809231507788399666318826988985310471583460867263392879628779521668571721395,2746463093809231507788399666318826988985310471583460867263392879643310363939525395089⟩
def b165 : Box := ⟨-24771604054266146693785642679706173082306252813617576952231763366849710300263529285654,-24771604054266146693785642679706173082306252813617576952231763366720878535339327631491⟩
def b166 : Box := ⟨36126622865978178958922268122276871219327934013560847126717845406957747860261285876330,36126622865978178958922268122276871219327934013560847126717845407187246679476721664943⟩
def b167 : Box := ⟨-11689015705813800615607418167584085965879398168148905979497109904102732786278907058418,-11689015705813800615607418167584085965879398168148905979497109903991828662155700123350⟩
def b754 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049650965074907524462953811716491⟩
def b755 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b789 : Box := ⟨-9278618673660022550542305996299282638723709542673378026791304937430488543153648053705,-9278618673660022550542305996299282638723709542673378026791304937342454006886947547682⟩
def b790 : Box := ⟨26848004192318156408379962125977588580604224470887469099926540469527259317107637822625,26848004192318156408379962125977588580604224470887469099926540469844792672589774117261⟩
def b791 : Box := ⟨21311665525904293486199313703046257772115711596384831471620057049652749746546020927544,21311665525904293486199313703046257772115711596384831471620057049904804410158208595155⟩
def b792 : Box := ⟨-3459938528361853207586328976659915310190541217232745480611706317196960553717508358110,-3459938528361853207586328976659915310190541217232745480611706316816074125181119036336⟩
def b793 : Box := ⟨-2746463093809231507788399666318826988985310471583460867263623713533277671895204691114,-2746463093809231507788399666318826988985310471583460867263623713230934000083415625954⟩
def b794 : Box := ⟨-230833904498150226632969719,-230833587623636143890230865⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (F x).eval x.u<0 := by
  rw [evalF]
  exact negative_of_box (c794 h) (by decide +kernel)
end LeftFLow
namespace LeftFHigh

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b99 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b100 : Box := ⟨-180772805182086138856750634149145423459622270293600995981750302558578081824305615738637,-180772805182086138856750634149145423459622270293600995981750302558494003915644297300421⟩
def b101 : Box := ⟨-641439512967991565412884835649796444421641285729586262723376202764457033730074737253698,-641439512967991565412884835649796444421641285729586262723376202763586091991524636096489⟩
def b102 : Box := ⟨411630187317501354100173120974340215527103654166080402137675835492029718379853883840508,411630187317501354100173120974340215527103654166080402137675835492113796287713372864764⟩
def b103 : Box := ⟨-161970402163946897133464326115360450996218098623591590048174301436592527948365750783974,-161970402163946897133464326115360450996218098623591590048174301436559444514418073920847⟩
def b104 : Box := ⟨161970402163946897133464326115360450996218098623591590048174301436559444514418073920847,161970402163946897133464326115360450996218098623591590048174301436592527948365750783974⟩
def b105 : Box := ⟨-479469110804044668279420509534435993425423187105994672675201901327897589215656663332851,-479469110804044668279420509534435993425423187105994672675201901326993564043158885312515⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114413231921105078245271936072102422815934771070587879959994212,-5753629329648536019353046114413231921105078245271936072102422815923922768517906623750180⟩
def b108 : Box := ⟨-668396116236776124535474520830151618783981698874688114016673509814396145253220529105314,-668396116236776124535474520830151618783981698874688114016673509813501139631975083409133⟩
def b109 : Box := ⟨-1738033409359524406580236750550037674906156392226919441311096373657313065187518593555,-1738033409359524406580236750550037674906156392226919441311096373654036053348177616210⟩
def b110 : Box := ⟨11616947807056689759467612049651606856808274160621580664248746317568807664193531930429,11616947807056689759467612049651606856808274160621580664248746317606266580769197976373⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049651606856808274160621580664248746317606266580769197976373,-11616947807056689759467612049651606856808274160621580664248746317568807664193531930429⟩
def b113 : Box := ⟨13383052192943310240532387950348393143191725839378419335751253682393733419230802023627,13383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b114 : Box := ⟨-775387012794595598372818056910780399806259414953599639015318655783123195928135649017698,-775387012794595598372818056910780399806259414953599639015318655782618728480978714872161⟩
def b115 : Box := ⟨305103343157316503437581606383162335758189097509499324436821432044094987770159934709765,305103343157316503437581606383162335758189097509499324436821432044293488298207158872759⟩
def b116 : Box := ⟨-5302798037146997241558607309257716798819719534480754663632836996977661946873807819517,-5302798037146997241558607309257716798819719534480754663632836996964213668701101598929⟩
def b117 : Box := ⟨5302798037146997241558607309257716798819719534480754663632836996964213668701101598929,5302798037146997241558607309257716798819719534480754663632836996977661946873807819517⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051319568945792691667839195724648329015772407424573254270472,376739625364997291799653758051319568945792691667839195724648329015940563240292232318984⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-1506958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b124 : Box := ⟨-906958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-906958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b125 : Box := ⟨19977741459010027331799978737571327928563610243922173715097465212508780843461396547206,19977741459010027331799978737571327928563610243922173715097465212568362799562587155929⟩
def b126 : Box := ⟨50419260694096681527145571714197238362793323308373306001837171271991559797385938595197,50419260694096681527145571714197238362793323308373306001837171272155186759942030132290⟩
def b127 : Box := ⟨-48094177613158125877848271094739010921336123768804166878592838868407479517007501706614,-48094177613158125877848271094739010921336123768804166878592838868249841361638976595251⟩
def b128 : Box := ⟨2325083080938555649297300619458227441457199539569139123244332403584080280378436888583,2325083080938555649297300619458227441457199539569139123244332403905345398303053537039⟩
def b129 : Box := ⟨-121378729618726864665387959154698594592022938197222707992841162994033593024929312111731,-121378729618726864665387959154698594592022938197222707992841162993603838674158942239028⟩
def b130 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b131 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b132 : Box := ⟨-186044729601560090250529578406201557031439146294350458739079832104386201339767679270909,-186044729601560090250529578406201557031439146294350458739079832103980858313983573598197⟩
def b133 : Box := ⟨66991083063771781234438919870961189880873407636696889869483001513852610687357315023505,66991083063771781234438919870961189880873407636696889869483001514366442945987173920464⟩
def b134 : Box := ⟨-376739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-376739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b135 : Box := ⟨-76739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-76739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513195689457926916678391957246483290159405632402922323189840,-767396253649972917996537580513195689457926916678391957246483290157724074245732542704720⟩
def b138 : Box := ⟨-13031077428951366770441686684326093240319497224041557361160415751641982493906184825353,-13031077428951366770441686684326093240319497224041557361160415751613428126532872621465⟩
def b139 : Box := ⟨-2603314958079315137616591290236659983090890101115293965871659371878770341783833568657,-2603314958079315137616591290236659983090890101115293965871659371865301653261507382773⟩
def b140 : Box := ⟨24243632766862498992080519439920217870582456211837725314813253376959575220596189498225,24243632766862498992080519439920217870582456211837725314813253377065519679708085397597⟩
def b141 : Box := ⟨-8729659904533226333302223178631890600155873201483952991795860103867568625986779355444,-8729659904533226333302223178631890600155873201483952991795860103781481866544402674239⟩
def b142 : Box := ⟨-94697201962853002758441392690742283201180280465519245336367163003035786331298898401071,-94697201962853002758441392690742283201180280465519245336367163003022338053126192180483⟩
def b143 : Box := ⟨113383052192943310240532387950348393143191725839378419335751253682393733419230802023627,113383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b144 : Box := ⟨2465266423581531040418555631228855142149261034489480393252207569651125796705476228103,2465266423581531040418555631228855142149261034489480393252207569664230368914485234730⟩
def b145 : Box := ⟨-2951717957665770139832849949621797382570102367125222200572351010697912384032971336557,-2951717957665770139832849949621797382570102367125222200572351010681666000317648505971⟩
def b146 : Box := ⟨-22958041884368188137618442329153421227265755406619583326536974663521686839412899253232,-22958041884368188137618442329153421227265755406619583326536974663418100049825597950050⟩
def b147 : Box := ⟨-25909759842033958277451292278775218609835857773744805527109325674219599223445870589789,-25909759842033958277451292278775218609835857773744805527109325674099766050143246456021⟩
def b148 : Box := ⟨27488170793517213583633008762519129732207614975007512439701547646635629972591306224707,27488170793517213583633008762519129732207614975007512439701547646764834436134728498381⟩
def b149 : Box := ⟨8266743670466029974029994215699737145005418122668283383150288457217941274008296606289,8266743670466029974029994215699737145005418122668283383150288457300637015408212308107⟩
def b150 : Box := ⟨35754914463983243557663002978218866877213033097675795822851836103853571246599602830996,35754914463983243557663002978218866877213033097675795822851836104065471451542940806488⟩
def b151 : Box := ⟨-9897954845823353163312659389367064249398842855042645626742352983631988640137744735469,-9897954845823353163312659389367064249398842855042645626742352983531110808727002760194⟩
def b152 : Box := ⟨281196670227700467369844035089971846836049437093980474011185309977653724963095493292,281196670227700467369844035089971846836049437093980474011185309979079995025040160359⟩
def b153 : Box := ⟨709676228997756025517746817079508687182827198610604524444373808674484459103690732247,709676228997756025517746817079508687182827198610604524444373808678270619883507158911⟩
def b154 : Box := ⟨1419352457995512051035493634159017374365654397221209048888747617348968918207381464494,1419352457995512051035493634159017374365654397221209048888747617356541239767014317822⟩
def b155 : Box := ⟨1791060859990447452294758778217021716480555313106260352754756920460717853428697363156,1791060859990447452294758778217021716480555313106260352754756920470744146141162322949⟩
def b156 : Box := ⟨-281196670227700467369844035089971846836049437093980474011185309979079995025040160359,-281196670227700467369844035089971846836049437093980474011185309977653724963095493292⟩
def b157 : Box := ⟨-1419352457995512051035493634159017374365654397221209048888747617356541239767014317822,-1419352457995512051035493634159017374365654397221209048888747617348968918207381464494⟩
def b158 : Box := ⟨-1791060859990447452294758778217021716480555313106260352754756920470744146141162322949,-1791060859990447452294758778217021716480555313106260352754756920460717853428697363156⟩
def b159 : Box := ⟨-1138155787767811583665649599069045527529604960127228574877562307378887514803918824530,-1138155787767811583665649599069045527529604960127228574877562307369888923182341304135⟩
def b160 : Box := ⟨-371708401994935401259265144058004342114900915885051303866009303121775227933780858455,-371708401994935401259265144058004342114900915885051303866009303104176613661683045334⟩
def b161 : Box := ⟨281196670227700467369844035089971846836049437093980474011185309977653724963095493292,281196670227700467369844035089971846836049437093980474011185309979079995025040160359⟩
def b162 : Box := ⟨1138155787767811583665649599069045527529604960127228574877562307369888923182341304135,1138155787767811583665649599069045527529604960127228574877562307378887514803918824530⟩
def b163 : Box := ⟨371708401994935401259265144058004342114900915885051303866009303104176613661683045334,371708401994935401259265144058004342114900915885051303866009303121775227933780858455⟩
def b164 : Box := ⟨2746463093809231507788399666318826988985310471583460867263392879628779521668571721395,2746463093809231507788399666318826988985310471583460867263392879643310363939525395089⟩
def b165 : Box := ⟨-24771604054266146693785642679706173082306252813617576952231763366849710300263529285654,-24771604054266146693785642679706173082306252813617576952231763366720878535339327631491⟩
def b166 : Box := ⟨36126622865978178958922268122276871219327934013560847126717845406957747860261285876330,36126622865978178958922268122276871219327934013560847126717845407187246679476721664943⟩
def b167 : Box := ⟨-11689015705813800615607418167584085965879398168148905979497109904102732786278907058418,-11689015705813800615607418167584085965879398168148905979497109903991828662155700123350⟩
def b754 : Box := ⟨79378956339712062309928991082195202315632857033480239049659781282538691619263577240521,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b755 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b789 : Box := ⟨-9278618673660022550542305996299282638723709542673378026792335465325152826881474110754,-9278618673660022550542305996299282638723709542673378026792335465237118290614773604731⟩
def b790 : Box := ⟨26848004192318156408379962125977588580604224470887469099925509941632595033379811765576,26848004192318156408379962125977588580604224470887469099925509941950128388861948060212⟩
def b791 : Box := ⟨21311665525904293486199313703046257772115711596384831471621606003159594862208479272986,21311665525904293486199313703046257772115711596384831471621606003411649525820666940597⟩
def b792 : Box := ⟨-3459938528361853207586328976659915310190541217232745480610157363690115438055050012668,-3459938528361853207586328976659915310190541217232745480610157363309229009518660690894⟩
def b793 : Box := ⟨-2746463093809231507788399666318826988985310471583460867262699205769927778950371672487,-2746463093809231507788399666318826988985310471583460867262699205467584107138582607327⟩
def b794 : Box := ⟨693673858851742718200048908,693674175726256800942787762⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(F x).eval x.u := by
  rw [evalF]
  exact positive_of_box (c794 h) (by decide +kernel)
end LeftFHigh
namespace LeftFSlope

def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b15 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b28 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b31 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b42 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b44 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b45 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b46 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b47 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b48 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b49 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b50 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b51 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b52 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b53 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b54 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b55 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b56 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b57 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b58 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b59 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b60 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b61 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b62 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b63 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b64 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b65 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b68 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b70 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b71 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b72 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b73 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b74 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b75 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b76 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b77 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b99 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b100 : Box := ⟨-180772805182086138856750634149145423459622270293600995981750302558578081824305615738637,-180772805182086138856750634149145423459622270293600995981750302558494003915644297300421⟩
def b101 : Box := ⟨-641439512967991565412884835649796444421641285729586262723376202764457033730074737253698,-641439512967991565412884835649796444421641285729586262723376202763586091991524636096489⟩
def b102 : Box := ⟨411630187317501354100173120974340215527103654166080402137675835492029718379853883840508,411630187317501354100173120974340215527103654166080402137675835492113796287713372864764⟩
def b103 : Box := ⟨-161970402163946897133464326115360450996218098623591590048174301436592527948365750783974,-161970402163946897133464326115360450996218098623591590048174301436559444514418073920847⟩
def b104 : Box := ⟨161970402163946897133464326115360450996218098623591590048174301436559444514418073920847,161970402163946897133464326115360450996218098623591590048174301436592527948365750783974⟩
def b105 : Box := ⟨-479469110804044668279420509534435993425423187105994672675201901327897589215656663332851,-479469110804044668279420509534435993425423187105994672675201901326993564043158885312515⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114413231921105078245271936072102422815934771070587879959994212,-5753629329648536019353046114413231921105078245271936072102422815923922768517906623750180⟩
def b108 : Box := ⟨-668396116236776124535474520830151618783981698874688114016673509814396145253220529105314,-668396116236776124535474520830151618783981698874688114016673509813501139631975083409133⟩
def b109 : Box := ⟨-1738033409359524406580236750550037674906156392226919441311096373657313065187518593555,-1738033409359524406580236750550037674906156392226919441311096373654036053348177616210⟩
def b110 : Box := ⟨11616947807056689759467612049651606856808274160621580664248746317568807664193531930429,11616947807056689759467612049651606856808274160621580664248746317606266580769197976373⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049651606856808274160621580664248746317606266580769197976373,-11616947807056689759467612049651606856808274160621580664248746317568807664193531930429⟩
def b113 : Box := ⟨13383052192943310240532387950348393143191725839378419335751253682393733419230802023627,13383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b114 : Box := ⟨-775387012794595598372818056910780399806259414953599639015318655783123195928135649017698,-775387012794595598372818056910780399806259414953599639015318655782618728480978714872161⟩
def b115 : Box := ⟨305103343157316503437581606383162335758189097509499324436821432044094987770159934709765,305103343157316503437581606383162335758189097509499324436821432044293488298207158872759⟩
def b116 : Box := ⟨-5302798037146997241558607309257716798819719534480754663632836996977661946873807819517,-5302798037146997241558607309257716798819719534480754663632836996964213668701101598929⟩
def b117 : Box := ⟨5302798037146997241558607309257716798819719534480754663632836996964213668701101598929,5302798037146997241558607309257716798819719534480754663632836996977661946873807819517⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051319568945792691667839195724648329015772407424573254270472,376739625364997291799653758051319568945792691667839195724648329015940563240292232318984⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-1506958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b124 : Box := ⟨-906958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-906958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b125 : Box := ⟨19977741459010027331799978737571327928563610243922173715097465212508780843461396547206,19977741459010027331799978737571327928563610243922173715097465212568362799562587155929⟩
def b126 : Box := ⟨50419260694096681527145571714197238362793323308373306001837171271991559797385938595197,50419260694096681527145571714197238362793323308373306001837171272155186759942030132290⟩
def b127 : Box := ⟨-48094177613158125877848271094739010921336123768804166878592838868407479517007501706614,-48094177613158125877848271094739010921336123768804166878592838868249841361638976595251⟩
def b128 : Box := ⟨2325083080938555649297300619458227441457199539569139123244332403584080280378436888583,2325083080938555649297300619458227441457199539569139123244332403905345398303053537039⟩
def b129 : Box := ⟨-121378729618726864665387959154698594592022938197222707992841162994033593024929312111731,-121378729618726864665387959154698594592022938197222707992841162993603838674158942239028⟩
def b130 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b131 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b132 : Box := ⟨-186044729601560090250529578406201557031439146294350458739079832104386201339767679270909,-186044729601560090250529578406201557031439146294350458739079832103980858313983573598197⟩
def b133 : Box := ⟨66991083063771781234438919870961189880873407636696889869483001513852610687357315023505,66991083063771781234438919870961189880873407636696889869483001514366442945987173920464⟩
def b134 : Box := ⟨-376739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-376739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b135 : Box := ⟨-76739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-76739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513195689457926916678391957246483290159405632402922323189840,-767396253649972917996537580513195689457926916678391957246483290157724074245732542704720⟩
def b138 : Box := ⟨-13031077428951366770441686684326093240319497224041557361160415751641982493906184825353,-13031077428951366770441686684326093240319497224041557361160415751613428126532872621465⟩
def b139 : Box := ⟨-2603314958079315137616591290236659983090890101115293965871659371878770341783833568657,-2603314958079315137616591290236659983090890101115293965871659371865301653261507382773⟩
def b140 : Box := ⟨24243632766862498992080519439920217870582456211837725314813253376959575220596189498225,24243632766862498992080519439920217870582456211837725314813253377065519679708085397597⟩
def b141 : Box := ⟨-8729659904533226333302223178631890600155873201483952991795860103867568625986779355444,-8729659904533226333302223178631890600155873201483952991795860103781481866544402674239⟩
def b142 : Box := ⟨-94697201962853002758441392690742283201180280465519245336367163003035786331298898401071,-94697201962853002758441392690742283201180280465519245336367163003022338053126192180483⟩
def b143 : Box := ⟨113383052192943310240532387950348393143191725839378419335751253682393733419230802023627,113383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b145 : Box := ⟨-2951717957665770139832849949621797382570102367125222200572351010697912384032971336557,-2951717957665770139832849949621797382570102367125222200572351010681666000317648505971⟩
def b146 : Box := ⟨-22958041884368188137618442329153421227265755406619583326536974663521686839412899253232,-22958041884368188137618442329153421227265755406619583326536974663418100049825597950050⟩
def b147 : Box := ⟨-25909759842033958277451292278775218609835857773744805527109325674219599223445870589789,-25909759842033958277451292278775218609835857773744805527109325674099766050143246456021⟩
def b148 : Box := ⟨27488170793517213583633008762519129732207614975007512439701547646635629972591306224707,27488170793517213583633008762519129732207614975007512439701547646764834436134728498381⟩
def b149 : Box := ⟨8266743670466029974029994215699737145005418122668283383150288457217941274008296606289,8266743670466029974029994215699737145005418122668283383150288457300637015408212308107⟩
def b150 : Box := ⟨35754914463983243557663002978218866877213033097675795822851836103853571246599602830996,35754914463983243557663002978218866877213033097675795822851836104065471451542940806488⟩
def b151 : Box := ⟨-9897954845823353163312659389367064249398842855042645626742352983631988640137744735469,-9897954845823353163312659389367064249398842855042645626742352983531110808727002760194⟩
def b152 : Box := ⟨281196670227700467369844035089971846836049437093980474011185309977653724963095493292,281196670227700467369844035089971846836049437093980474011185309979079995025040160359⟩
def b153 : Box := ⟨709676228997756025517746817079508687182827198610604524444373808674484459103690732247,709676228997756025517746817079508687182827198610604524444373808678270619883507158911⟩
def b154 : Box := ⟨1419352457995512051035493634159017374365654397221209048888747617348968918207381464494,1419352457995512051035493634159017374365654397221209048888747617356541239767014317822⟩
def b155 : Box := ⟨1791060859990447452294758778217021716480555313106260352754756920460717853428697363156,1791060859990447452294758778217021716480555313106260352754756920470744146141162322949⟩
def b157 : Box := ⟨-1419352457995512051035493634159017374365654397221209048888747617356541239767014317822,-1419352457995512051035493634159017374365654397221209048888747617348968918207381464494⟩
def b158 : Box := ⟨-1791060859990447452294758778217021716480555313106260352754756920470744146141162322949,-1791060859990447452294758778217021716480555313106260352754756920460717853428697363156⟩
def b159 : Box := ⟨-1138155787767811583665649599069045527529604960127228574877562307378887514803918824530,-1138155787767811583665649599069045527529604960127228574877562307369888923182341304135⟩
def b160 : Box := ⟨-371708401994935401259265144058004342114900915885051303866009303121775227933780858455,-371708401994935401259265144058004342114900915885051303866009303104176613661683045334⟩
def b162 : Box := ⟨1138155787767811583665649599069045527529604960127228574877562307369888923182341304135,1138155787767811583665649599069045527529604960127228574877562307378887514803918824530⟩
def b163 : Box := ⟨371708401994935401259265144058004342114900915885051303866009303104176613661683045334,371708401994935401259265144058004342114900915885051303866009303121775227933780858455⟩
def b165 : Box := ⟨-24771604054266146693785642679706173082306252813617576952231763366849710300263529285654,-24771604054266146693785642679706173082306252813617576952231763366720878535339327631491⟩
def b166 : Box := ⟨36126622865978178958922268122276871219327934013560847126717845406957747860261285876330,36126622865978178958922268122276871219327934013560847126717845407187246679476721664943⟩
def b167 : Box := ⟨-11689015705813800615607418167584085965879398168148905979497109904102732786278907058418,-11689015705813800615607418167584085965879398168148905979497109903991828662155700123350⟩
def b754 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b755 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b763 : Box := ⟨158757912679424124619857982164390404631265714066960478099301930149815048925907623432982,158757912679424124619857982164390404631265714066960478099319562565077383238527154481042⟩
def b766 : Box := ⟨63010187095819138089425087713410080603277041847588954845789627290723260258275111679929,63010187095819138089425087713410080603277041847588954845803623717935985338384998247435⟩
def b767 : Box := ⟨63010187095819138089425087713410080603277041847588954845789627290723260258275111679929,63010187095819138089425087713410080603277041847588954845803623717935985338384998247435⟩
def b768 : Box := ⟨126020374191638276178850175426820161206554083695177909691579254581446520516550223359858,126020374191638276178850175426820161206554083695177909691607247435871970676769996494870⟩
def b769 : Box := ⟨63010187095819138089425087713410080603277041847588954845789627290723260258275111679929,63010187095819138089425087713410080603277041847588954845803623717935985338384998247435⟩
def b770 : Box := ⟨189030561287457414268275263140230241809831125542766864537368881872169780774825335039787,189030561287457414268275263140230241809831125542766864537410871153807956015154994742305⟩
def b795 : Box := ⟨57353872383594506452698022517969913801561920486178922993291305009454725834272984633269,57353872383594506452698022517969913801561920486178922993297675005983060063374929653395⟩
def b796 : Box := ⟨32582268329328359758912379838263740719255667672561346041059541642605015534009455347615,32582268329328359758912379838263740719255667672561346041065911639262181528035602021904⟩
def b797 : Box := ⟨-22095811997678879220449092667816097385995745940113890075081694498949284205921430186375,-22095811997678879220449092667816097385995745940113890075076786365014196823450377639196⟩
def b798 : Box := ⟨10486456331649480538463287170447643333259921732447455965977847143655731328088025161240,10486456331649480538463287170447643333259921732447455965989125274247984704585224382708⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c795 {x : Inputs} (h : Domain x) : b795.covers (v795 x) :=
  mul_sound (c:=b795) (c166 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c796 {x : Inputs} (h : Domain x) : b796.covers (v796 x) :=
  add_exact (c:=b796) (c165 (x:=x) h) (c795 (x:=x) h) (by decide +kernel)
private theorem c797 {x : Inputs} (h : Domain x) : b797.covers (v797 x) :=
  mul_sound (c:=b797) (c167 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c798 {x : Inputs} (h : Domain x) : b798.covers (v798 x) :=
  add_exact (c:=b798) (c796 (x:=x) h) (c797 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeF x := by
  rw [slopeF_eq]
  exact positive_of_box (c798 h) (by decide +kernel)
end LeftFSlope
namespace RightQLow

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b37 : Box := ⟨216069185530773690655636326487245597403412960963169612214794730064873717411163906432600,216069185530773690655636326487245597403412960963169612214794730064873717411163906432640⟩
def b38 : Box := ⟨81727226720370757111612510919791737572150665023782969619233152537113728782964795205676,81727226720370757111612510919791737572150665023782969619233152537113728782964795205704⟩
def b39 : Box := ⟨-81727226720370757111612510919791737572150665023782969619233152537113728782964795205704,-81727226720370757111612510919791737572150665023782969619233152537113728782964795205676⟩
def b40 : Box := ⟨134341958810402933544023815567453859831262295939386642595561577527759988628199111226896,134341958810402933544023815567453859831262295939386642595561577527759988628199111226964⟩
def b41 : Box := ⟨60507919771864265228218049878760342544913697431729178404421717885985139922151469976067,60507919771864265228218049878760342544913697431729178404421717885985139922151469976099⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b66 : Box := ⟨4965800225083630453380922687234298615017029117888268495080225607735562386060709949635,4965800225083630453380922687234298615017029117888268495080225607735562386060709949936⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b69 : Box := ⟨18786667253257828037657233914924977289925336331421035514287937054078670118009132292839,18786667253257828037657233914924977289925336331421035514287937054078670118009132294003⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b754 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246170180483742⟩
def b755 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b756 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694820861520905⟩
def b757 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626411232450130249,-176244465196834045158198525367504695943287371802549876287803349069858626411232450129814⟩
def b758 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886531367381661493,357695250592235131730890874179231575996997133554432806691247076653888886531367381663361⟩
def b759 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912846863991615512,170779002730056198679850427039684111789181241863673043752503864797147912846863991616405⟩
def b760 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911533865850589793,-39348523785262328512565512184633775940633654512253933925769654506121911533865850587611⟩
def b761 : Box := ⟨-18786667253257828037657233914924977289925336331421035514287937054078670118428546297276,-18786667253257828037657233914924977289925336331421035514287937054078670118428546296233⟩
def b762 : Box := ⟨-419414004437,-419414002230⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (Q x).eval x.u<0 := by
  rw [evalQ]
  exact negative_of_box (c762 h) (by decide +kernel)
end RightQLow
namespace RightQHigh

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b37 : Box := ⟨216069185530773690655636326487245597403412960963169612214794730064873717411163906432600,216069185530773690655636326487245597403412960963169612214794730064873717411163906432640⟩
def b38 : Box := ⟨81727226720370757111612510919791737572150665023782969619233152537113728782964795205676,81727226720370757111612510919791737572150665023782969619233152537113728782964795205704⟩
def b39 : Box := ⟨-81727226720370757111612510919791737572150665023782969619233152537113728782964795205704,-81727226720370757111612510919791737572150665023782969619233152537113728782964795205676⟩
def b40 : Box := ⟨134341958810402933544023815567453859831262295939386642595561577527759988628199111226896,134341958810402933544023815567453859831262295939386642595561577527759988628199111226964⟩
def b41 : Box := ⟨60507919771864265228218049878760342544913697431729178404421717885985139922151469976067,60507919771864265228218049878760342544913697431729178404421717885985139922151469976099⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b66 : Box := ⟨4965800225083630453380922687234298615017029117888268495080225607735562386060709949635,4965800225083630453380922687234298615017029117888268495080225607735562386060709949936⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b69 : Box := ⟨18786667253257828037657233914924977289925336331421035514287937054078670118009132292839,18786667253257828037657233914924977289925336331421035514287937054078670118009132294003⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b754 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246972009896770,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b755 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b756 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694019032108785,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b757 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626413809516579403,-176244465196834045158198525367504695943287371802549876287803349069858626413809516578969⟩
def b758 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528790315212339,357695250592235131730890874179231575996997133554432806691247076653888886528790315214206⟩
def b759 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912848501695661252,170779002730056198679850427039684111789181241863673043752503864797147912848501695662144⟩
def b760 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911532228146544053,-39348523785262328512565512184633775940633654512253933925769654506121911532228146541872⟩
def b761 : Box := ⟨-18786667253257828037657233914924977289925336331421035514287937054078670117962144417588,-18786667253257828037657233914924977289925336331421035514287937054078670117962144416546⟩
def b762 : Box := ⟨46987875251,46987877457⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  mul_sound (c:=b37) (c17 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c13 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  neg_exact (c:=b39) (c38 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  add_exact (c:=b40) (c37 (x:=x) h) (c39 (x:=x) h) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c0 (x:=x) h) (c40 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} (h : Domain x) : b66.covers (v66 x) :=
  add_exact (c:=b66) (c41 (x:=x) h) (c65 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c69 {x : Inputs} (h : Domain x) : b69.covers (v69 x) :=
  mul_sound (c:=b69) (c66 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c756 {x : Inputs} (h : Domain x) : b756.covers (v756 x) :=
  add_exact (c:=b756) (c72 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c757 {x : Inputs} (h : Domain x) : b757.covers (v757 x) :=
  mul_sound (c:=b757) (c754 (x:=x) h) (c756 (x:=x) h) (by decide +kernel)
private theorem c758 {x : Inputs} (h : Domain x) : b758.covers (v758 x) :=
  add_exact (c:=b758) (c71 (x:=x) h) (c757 (x:=x) h) (by decide +kernel)
private theorem c759 {x : Inputs} (h : Domain x) : b759.covers (v759 x) :=
  mul_sound (c:=b759) (c754 (x:=x) h) (c758 (x:=x) h) (by decide +kernel)
private theorem c760 {x : Inputs} (h : Domain x) : b760.covers (v760 x) :=
  add_exact (c:=b760) (c70 (x:=x) h) (c759 (x:=x) h) (by decide +kernel)
private theorem c761 {x : Inputs} (h : Domain x) : b761.covers (v761 x) :=
  mul_sound (c:=b761) (c754 (x:=x) h) (c760 (x:=x) h) (by decide +kernel)
private theorem c762 {x : Inputs} (h : Domain x) : b762.covers (v762 x) :=
  add_exact (c:=b762) (c69 (x:=x) h) (c761 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(Q x).eval x.u := by
  rw [evalQ]
  exact positive_of_box (c762 h) (by decide +kernel)
end RightQHigh
namespace RightQSlope

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b754 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b755 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b763 : Box := ⟨95488549231390593537727489280652642121555858220922801464367000813342416492340360967484,95488549231390593537727489280652642121555858220922801464367000813342416493944019793540⟩
def b764 : Box := ⟨509851288377192335115617232508688097900821731630411189550320094417440091215425733286392,509851288377192335115617232508688097900821731630411189550320094417440091223988304665831⟩
def b765 : Box := ⟨299723761861873807923201293284370210171006835254484211872046575114170266834695891081087,299723761861873807923201293284370210171006835254484211872046575114170266843258462461815⟩
def b766 : Box := ⟨22795157585789262779685890488467409154152175877632144689167746642454579703924711559425,22795157585789262779685890488467409154152175877632144689167746642454579704690366833237⟩
def b767 : Box := ⟨22795157585789262779685890488467409154152175877632144689167746642454579703924711559425,22795157585789262779685890488467409154152175877632144689167746642454579704690366833237⟩
def b768 : Box := ⟨45590315171578525559371780976934818308304351755264289378335493284909159407849423118850,45590315171578525559371780976934818308304351755264289378335493284909159409380733666474⟩
def b769 : Box := ⟨22795157585789262779685890488467409154152175877632144689167746642454579703924711559425,22795157585789262779685890488467409154152175877632144689167746642454579704690366833237⟩
def b770 : Box := ⟨68385472757367788339057671465402227462456527632896434067503239927363739111774134678275,68385472757367788339057671465402227462456527632896434067503239927363739114071100499711⟩
def b771 : Box := ⟨-285090072286139078126480384181544075226031062317091559626683417048156178921017969605147,-285090072286139078126480384181544075226031062317091559626683417048156178911442220170206⟩
def b772 : Box := ⟨14633689575734729796720909102826134944975772937392652245363158066014087913677921475940,14633689575734729796720909102826134944975772937392652245363158066014087931816242291609⟩
def b773 : Box := ⟨10883382636839723830868605512521421247447396820831302186238289937813260209631865029260,10883382636839723830868605512521421247447396820831302186238289937813260210180199864068⟩
def b774 : Box := ⟨10883382636839723830868605512521421247447396820831302186238289937813260209631865029260,10883382636839723830868605512521421247447396820831302186238289937813260210180199864068⟩
def b775 : Box := ⟨21766765273679447661737211025042842494894793641662604372476579875626520419263730058520,21766765273679447661737211025042842494894793641662604372476579875626520420360399728136⟩
def b776 : Box := ⟨10883382636839723830868605512521421247447396820831302186238289937813260209631865029260,10883382636839723830868605512521421247447396820831302186238289937813260210180199864068⟩
def b777 : Box := ⟨32650147910519171492605816537564263742342190462493906558714869813439780628895595087780,32650147910519171492605816537564263742342190462493906558714869813439780630540599592204⟩
def b778 : Box := ⟨10883382636839723830868605512521421247447396820831302186238289937813260209631865029260,10883382636839723830868605512521421247447396820831302186238289937813260210180199864068⟩
def b779 : Box := ⟨43533530547358895323474422050085684989789587283325208744953159751253040838527460117040,43533530547358895323474422050085684989789587283325208744953159751253040840720799456272⟩
def b780 : Box := ⟨58167220123093625120195331152911819934765360220717860990316317817267128752205381592980,58167220123093625120195331152911819934765360220717860990316317817267128772537041747881⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c764 {x : Inputs} (h : Domain x) : b764.covers (v764 x) :=
  mul_sound (c:=b764) (c71 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c765 {x : Inputs} (h : Domain x) : b765.covers (v765 x) :=
  add_exact (c:=b765) (c70 (x:=x) h) (c764 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c771 {x : Inputs} (h : Domain x) : b771.covers (v771 x) :=
  mul_sound (c:=b771) (c72 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c772 {x : Inputs} (h : Domain x) : b772.covers (v772 x) :=
  add_exact (c:=b772) (c765 (x:=x) h) (c771 (x:=x) h) (by decide +kernel)
private theorem c773 {x : Inputs} (h : Domain x) : b773.covers (v773 x) :=
  mul_sound (c:=b773) (c755 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c774 {x : Inputs} (h : Domain x) : b774.covers (v774 x) :=
  mul_sound (c:=b774) (c754 (x:=x) h) (c766 (x:=x) h) (by decide +kernel)
private theorem c775 {x : Inputs} (h : Domain x) : b775.covers (v775 x) :=
  add_exact (c:=b775) (c773 (x:=x) h) (c774 (x:=x) h) (by decide +kernel)
private theorem c776 {x : Inputs} (h : Domain x) : b776.covers (v776 x) :=
  mul_sound (c:=b776) (c755 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c777 {x : Inputs} (h : Domain x) : b777.covers (v777 x) :=
  add_exact (c:=b777) (c775 (x:=x) h) (c776 (x:=x) h) (by decide +kernel)
private theorem c778 {x : Inputs} (h : Domain x) : b778.covers (v778 x) :=
  mul_sound (c:=b778) (c754 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c779 {x : Inputs} (h : Domain x) : b779.covers (v779 x) :=
  add_exact (c:=b779) (c777 (x:=x) h) (c778 (x:=x) h) (by decide +kernel)
private theorem c780 {x : Inputs} (h : Domain x) : b780.covers (v780 x) :=
  add_exact (c:=b780) (c772 (x:=x) h) (c779 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeQ x := by
  rw [slopeQ_eq]
  exact positive_of_box (c780 h) (by decide +kernel)
end RightQSlope
namespace RightPLow

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613089609661703983465702890610285405331926890555097203777334699229801,354136714067360956613089609661703983465702890610285405331926890555097203817511274955175⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075389455981982801326596840147482459923333319170444925452598,2146171503553410790385345245075389455981982801326596840147482459923333319190501255801596⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661703983465702890610285405331926890555097203817511274955175,-354136714067360956613089609661703983465702890610285405331926890555097203777334699229801⟩
def b86 : Box := ⟨354136714067360956613089609661703983465702890610285405331926890555097203777334699229801,354136714067360956613089609661703983465702890610285405331926890555097203817511274955175⟩
def b87 : Box := ⟨2500308217620771746998434854737093439447685691936882245479409350478430522947779624682399,2500308217620771746998434854737093439447685691936882245479409350478430523008012530756771⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368546719723842845968441122739704675239215261473889812341199,1250154108810385873499217427368546719723842845968441122739704675239215261504006265378386⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439,-1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631⟩
def b93 : Box := ⟨1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631,1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439⟩
def b94 : Box := ⟨1465123104185989486000623413703584545478877594065309885468477241342277103610464583899064,1465123104185989486000623413703584545478877594065309885468477241342277103616212793865705⟩
def b95 : Box := ⟨39348523785262328512565512184633775940633654512253933925769654506121911530814966581089,39348523785262328512565512184633775940633654512253933925769654506121911535279030550575⟩
def b96 : Box := ⟨1504471627971251814513188925888218321419511248577563819394246895848399015141279550480153,1504471627971251814513188925888218321419511248577563819394246895848399015151491824416280⟩
def b97 : Box := ⟨752235813985625907256594462944109160709755624288781909697123447924199507570639775240076,752235813985625907256594462944109160709755624288781909697123447924199507575745912208140⟩
def b754 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b755 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b781 : Box := ⟨563866001303127261356767583918454745827194091334345143252032207181092445325233713543217,563866001303127261356767583918454745827194091334345143252032207181092445330339850511281⟩
def b782 : Box := ⟨-1062153330434996195921835489902368702683243793072636721713148751184939991398819646693383,-1062153330434996195921835489902368702683243793072636721713148751184939991389201226051328⟩
def b783 : Box := ⟨188000778375389677577381937466178017040599052895804401026555924054275270075070165647816,188000778375389677577381937466178017040599052895804401026555924054275270114805039327058⟩
def b784 : Box := ⟨-354136714067360956613089609661703983465702890610285405331926890554867901333368970258509,-354136714067360956613089609661703983465702890610285405331926890554867901258520463139292⟩
def b785 : Box := ⟨229302443965728971292,229302558990811815883⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(P x).eval x.u := by
  rw [evalP]
  exact positive_of_box (c785 h) (by decide +kernel)
end RightPLow
namespace RightPHigh

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b80 : Box := ⟨-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b81 : Box := ⟨354136714067360956613089609661703983465702890610285405331926890555097203777334699229801,354136714067360956613089609661703983465702890610285405331926890555097203817511274955175⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075389455981982801326596840147482459923333319170444925452598,2146171503553410790385345245075389455981982801326596840147482459923333319190501255801596⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661703983465702890610285405331926890555097203817511274955175,-354136714067360956613089609661703983465702890610285405331926890555097203777334699229801⟩
def b86 : Box := ⟨354136714067360956613089609661703983465702890610285405331926890555097203777334699229801,354136714067360956613089609661703983465702890610285405331926890555097203817511274955175⟩
def b87 : Box := ⟨2500308217620771746998434854737093439447685691936882245479409350478430522947779624682399,2500308217620771746998434854737093439447685691936882245479409350478430523008012530756771⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368546719723842845968441122739704675239215261473889812341199,1250154108810385873499217427368546719723842845968441122739704675239215261504006265378386⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439,-1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631⟩
def b93 : Box := ⟨1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631,1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439⟩
def b94 : Box := ⟨1465123104185989486000623413703584545478877594065309885468477241342277103610464583899064,1465123104185989486000623413703584545478877594065309885468477241342277103616212793865705⟩
def b95 : Box := ⟨39348523785262328512565512184633775940633654512253933925769654506121911530814966581089,39348523785262328512565512184633775940633654512253933925769654506121911535279030550575⟩
def b96 : Box := ⟨1504471627971251814513188925888218321419511248577563819394246895848399015141279550480153,1504471627971251814513188925888218321419511248577563819394246895848399015151491824416280⟩
def b97 : Box := ⟨752235813985625907256594462944109160709755624288781909697123447924199507570639775240076,752235813985625907256594462944109160709755624288781909697123447924199507575745912208140⟩
def b754 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b755 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b781 : Box := ⟨563866001303127261356767583918454745827194091334345143252032207181176523233093202567472,563866001303127261356767583918454745827194091334345143252032207181176523238199339535536⟩
def b782 : Box := ⟨-1062153330434996195921835489902368702683243793072636721713148751184624282059335301455574,-1062153330434996195921835489902368702683243793072636721713148751184624282049716880813519⟩
def b783 : Box := ⟨188000778375389677577381937466178017040599052895804401026555924054590979414554510885625,188000778375389677577381937466178017040599052895804401026555924054590979454289384564867⟩
def b784 : Box := ⟨-354136714067360956613089609661703983465702890610285405331926890555304535303559202819709,-354136714067360956613089609661703983465702890610285405331926890555304535228710695700492⟩
def b785 : Box := ⟨-207331526224503589908,-207331411199420745317⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c80 {x : Inputs} : b80.covers (v80 x) :=
  const_exact (b:=b80) (n:=(-9)) (d:=1) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  mul_sound (c:=b81) (c77 (x:=x) h) (c80 (x:=x)) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c781 {x : Inputs} (h : Domain x) : b781.covers (v781 x) :=
  add_exact (c:=b781) (c97 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c782 {x : Inputs} (h : Domain x) : b782.covers (v782 x) :=
  mul_sound (c:=b782) (c754 (x:=x) h) (c781 (x:=x) h) (by decide +kernel)
private theorem c783 {x : Inputs} (h : Domain x) : b783.covers (v783 x) :=
  add_exact (c:=b783) (c90 (x:=x) h) (c782 (x:=x) h) (by decide +kernel)
private theorem c784 {x : Inputs} (h : Domain x) : b784.covers (v784 x) :=
  mul_sound (c:=b784) (c754 (x:=x) h) (c783 (x:=x) h) (by decide +kernel)
private theorem c785 {x : Inputs} (h : Domain x) : b785.covers (v785 x) :=
  add_exact (c:=b785) (c81 (x:=x) h) (c784 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (P x).eval x.u<0 := by
  rw [evalP]
  exact negative_of_box (c785 h) (by decide +kernel)
end RightPHigh
namespace RightPSlope

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b83 : Box := ⟨2146171503553410790385345245075389455981982801326596840147482459923333319170444925452598,2146171503553410790385345245075389455981982801326596840147482459923333319190501255801596⟩
def b84 : Box := ⟨900000000000000000000000000000000000000000000000000000000000000000000000000000000000000,900000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b85 : Box := ⟨-354136714067360956613089609661703983465702890610285405331926890555097203817511274955175,-354136714067360956613089609661703983465702890610285405331926890555097203777334699229801⟩
def b86 : Box := ⟨354136714067360956613089609661703983465702890610285405331926890555097203777334699229801,354136714067360956613089609661703983465702890610285405331926890555097203817511274955175⟩
def b87 : Box := ⟨2500308217620771746998434854737093439447685691936882245479409350478430522947779624682399,2500308217620771746998434854737093439447685691936882245479409350478430523008012530756771⟩
def b89 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b90 : Box := ⟨1250154108810385873499217427368546719723842845968441122739704675239215261473889812341199,1250154108810385873499217427368546719723842845968441122739704675239215261504006265378386⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b92 : Box := ⟨-1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439,-1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631⟩
def b93 : Box := ⟨1107427853593754354269732539524352969481880460510877078777230164688388217082057096323631,1107427853593754354269732539524352969481880460510877078777230164688388217084462584565439⟩
def b94 : Box := ⟨1465123104185989486000623413703584545478877594065309885468477241342277103610464583899064,1465123104185989486000623413703584545478877594065309885468477241342277103616212793865705⟩
def b95 : Box := ⟨39348523785262328512565512184633775940633654512253933925769654506121911530814966581089,39348523785262328512565512184633775940633654512253933925769654506121911535279030550575⟩
def b96 : Box := ⟨1504471627971251814513188925888218321419511248577563819394246895848399015141279550480153,1504471627971251814513188925888218321419511248577563819394246895848399015151491824416280⟩
def b97 : Box := ⟨752235813985625907256594462944109160709755624288781909697123447924199507570639775240076,752235813985625907256594462944109160709755624288781909697123447924199507575745912208140⟩
def b754 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b755 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b763 : Box := ⟨-376739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-376739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b766 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b767 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b768 : Box := ⟨709663726600792554052286434486316155313215301807999648334050216155840026772325685859714,709663726600792554052286434486316155313215301807999648334050216156473536362494818986884⟩
def b769 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b770 : Box := ⟨1064495589901188831078429651729474232969822952711999472501075324233760040158488528789571,1064495589901188831078429651729474232969822952711999472501075324234710304543742228480326⟩
def b786 : Box := ⟨-2833970387470784945895957414291053560679702887953273091760347718526353519160134112373648,-2833970387470784945895957414291053560679702887953273091760347718525088590871759447486754⟩
def b787 : Box := ⟨-1583816278660399072396739986922506840955860041984831969020643043287138257686244300032449,-1583816278660399072396739986922506840955860041984831969020643043285873329367753182108368⟩
def b788 : Box := ⟨-519320688759210241318310335193032607986037089272832496519567719053378217527755771242878,-519320688759210241318310335193032607986037089272832496519567719051163024824010953628042⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c83 {x : Inputs} (h : Domain x) : b83.covers (v83 x) :=
  mul_sound (c:=b83) (c75 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c84 {x : Inputs} : b84.covers (v84 x) :=
  const_exact (b:=b84) (n:=9) (d:=1) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  mul_sound (c:=b85) (c77 (x:=x) h) (c84 (x:=x)) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  neg_exact (c:=b86) (c85 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  add_exact (c:=b87) (c83 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} : b89.covers (v89 x) :=
  const_exact (b:=b89) (n:=1) (d:=2) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  mul_sound (c:=b90) (c87 (x:=x) h) (c89 (x:=x)) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c92 {x : Inputs} (h : Domain x) : b92.covers (v92 x) :=
  mul_sound (c:=b92) (c73 (x:=x) h) (c91 (x:=x)) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  neg_exact (c:=b93) (c92 (x:=x) h) (by decide +kernel)
private theorem c94 {x : Inputs} (h : Domain x) : b94.covers (v94 x) :=
  add_exact (c:=b94) (c75 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  neg_exact (c:=b95) (c77 (x:=x) h) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c94 (x:=x) h) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c89 (x:=x)) (c96 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c786 {x : Inputs} (h : Domain x) : b786.covers (v786 x) :=
  mul_sound (c:=b786) (c97 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c787 {x : Inputs} (h : Domain x) : b787.covers (v787 x) :=
  add_exact (c:=b787) (c90 (x:=x) h) (c786 (x:=x) h) (by decide +kernel)
private theorem c788 {x : Inputs} (h : Domain x) : b788.covers (v788 x) :=
  add_exact (c:=b788) (c770 (x:=x) h) (c787 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : slopeP x<0 := by
  rw [slopeP_eq]
  exact negative_of_box (c788 h) (by decide +kernel)
end RightPSlope
namespace RightFLow

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b99 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b100 : Box := ⟨-180772805182086138856750634149129908278065287215855593147318814153106421357274288849209,-180772805182086138856750634149129908278065287215855593147318814153022343448612970411018⟩
def b101 : Box := ⟨-641439512967991565412884835649704822406053862086611783506388760230670283255211666084465,-641439512967991565412884835649704822406053862086611783506388760229799341516661564927350⟩
def b102 : Box := ⟨411630187317501354100173120974345585117438467045563233554908759256892937754593938303141,411630187317501354100173120974345585117438467045563233554908759256977015662453427327396⟩
def b103 : Box := ⟨-161970402163946897133464326115469337459113686874739857853097469361162789376585462917701,-161970402163946897133464326115469337459113686874739857853097469361129705942637786054718⟩
def b104 : Box := ⟨161970402163946897133464326115469337459113686874739857853097469361129705942637786054718,161970402163946897133464326115469337459113686874739857853097469361162789376585462917701⟩
def b105 : Box := ⟨-479469110804044668279420509534235484946940175211871925653291290869540577312573880029747,-479469110804044668279420509534235484946940175211871925653291290868636552140076102009649⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114410825819363282102542463107839495490434486927750886560356964,-5753629329648536019353046114410825819363282102542463107839495490423638625680913224115788⟩
def b108 : Box := ⟨-668396116236776124535474520830094459731671855292817487042275188306890583811424057306280,-668396116236776124535474520830094459731671855292817487042275188305995578190178611610108⟩
def b109 : Box := ⟨-1738033409359524406580236750550764500527683751386538018110239986454425211157209678930,-1738033409359524406580236750550764500527683751386538018110239986451148199317868701585⟩
def b110 : Box := ⟨11616947807056689759467612049655471487608758470268447212402721135934898615259460986156,11616947807056689759467612049655471487608758470268447212402721135972357531835127032100⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049655471487608758470268447212402721135972357531835127032100,-11616947807056689759467612049655471487608758470268447212402721135934898615259460986156⟩
def b113 : Box := ⟨13383052192943310240532387950344528512391241529731552787597278864027642468164872967900,13383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b114 : Box := ⟨-775387012794595598372818056910768411638761546822620774503522336380563982688731243969505,-775387012794595598372818056910768411638761546822620774503522336380059515241574309823974⟩
def b115 : Box := ⟨305103343157316503437581606383358747837322262645723189900134224700377640233900584359780,305103343157316503437581606383358747837322262645723189900134224700576140761947808522500⟩
def b116 : Box := ⟨-5302798037146997241558607309263348075645275528618909519098740901359267002382273818884,-5302798037146997241558607309263348075645275528618909519098740901345818724209567598301⟩
def b117 : Box := ⟨5302798037146997241558607309263348075645275528618909519098740901345818724209567598301,5302798037146997241558607309263348075645275528618909519098740901359267002382273818884⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051308829765123065908873532890182481486045968675093145345208,376739625364997291799653758051308829765123065908873532890182481486214124490812123393718⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-1506958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b124 : Box := ⟨-906958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-906958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b125 : Box := ⟨19977741459010027331799978737591973702717721223809273325224245280281011423589389253639,19977741459010027331799978737591973702717721223809273325224245280340593379690579862344⟩
def b126 : Box := ⟨50419260694096681527145571714181241537039727930061582502596283404067763353792281272174,50419260694096681527145571714181241537039727930061582502596283404231390316348372809267⟩
def b127 : Box := ⟨-48094177613158125877848271094787806356999231723523636186304535713206771504468676536070,-48094177613158125877848271094787806356999231723523636186304535713049133349100151424753⟩
def b128 : Box := ⟨2325083080938555649297300619393435180040496206537946316291747690860991849323604736104,2325083080938555649297300619393435180040496206537946316291747691182256967248221384514⟩
def b129 : Box := ⟨-121378729618726864665387959154657795073811462541857013284801460432534952956950257154001,-121378729618726864665387959154657795073811462541857013284801460432105198606179887281299⟩
def b130 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b131 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b132 : Box := ⟨-186044729601560090250529578406260979702521036747898820128799493052246070396082456960755,-186044729601560090250529578406260979702521036747898820128799493051840727370298351288090⟩
def b133 : Box := ⟨66991083063771781234438919870996619808750070412579753160289780310488031380596315518603,66991083063771781234438919870996619808750070412579753160289780311001863639226174415560⟩
def b134 : Box := ⟨-376739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-376739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b135 : Box := ⟨-76739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-76739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513088297651230659088735328901824814862141244908121233937180,-767396253649972917996537580513088297651230659088735328901824814860459686750931453452080⟩
def b138 : Box := ⟨-13031077428951366770441686684327916849623866102506892292100895579437733486706869939263,-13031077428951366770441686684327916849623866102506892292100895579409179119333557735376⟩
def b139 : Box := ⟨-2603314958079315137616591290239714665858767997775052296930949870943815550719763427208,-2603314958079315137616591290239714665858767997775052296930949870930346862197437241327⟩
def b140 : Box := ⟨24243632766862498992080519439931354013860790420550884839362005201635653887633418161321,24243632766862498992080519439931354013860790420550884839362005201741598346745314060685⟩
def b141 : Box := ⟨-8729659904533226333302223178637729157114351178847347687689915417186494803126288987948,-8729659904533226333302223178637729157114351178847347687689915417100408043683912306744⟩
def b142 : Box := ⟨-94697201962853002758441392690736651924354724471381090480901259098654181275790432401699,-94697201962853002758441392690736651924354724471381090480901259098640732997617726181116⟩
def b143 : Box := ⟨113383052192943310240532387950344528512391241529731552787597278864027642468164872967900,113383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b144 : Box := ⟨2465266423581531040418555631231601241387352281262173074851842160880205119747689432726,2465266423581531040418555631231601241387352281262173074851842160893309691956698439350⟩
def b145 : Box := ⟨-2951717957665770139832849949625160266615430659634435293001073849356842266811901179325,-2951717957665770139832849949625160266615430659634435293001073849340595883096578348742⟩
def b146 : Box := ⟨-22958041884368188137618442329162601617283239004280950345141437122956155483742505373173,-22958041884368188137618442329162601617283239004280950345141437122852568694155204069999⟩
def b147 : Box := ⟨-25909759842033958277451292278787761883898669663915385638142510972312997750554406552498,-25909759842033958277451292278787761883898669663915385638142510972193164577251782418741⟩
def b148 : Box := ⟨27488170793517213583633008762530819304454105124498950752928591015859082976455365090190,27488170793517213583633008762530819304454105124498950752928591015988287439998787363855⟩
def b149 : Box := ⟨8266743670466029974029994215704774503764950387329016785164408829259272704511719276067,8266743670466029974029994215704774503764950387329016785164408829341968445911634977884⟩
def b150 : Box := ⟨35754914463983243557663002978235593808219055511827967538092999845118355680967084366257,35754914463983243557663002978235593808219055511827967538092999845330255885910422341739⟩
def b151 : Box := ⟨-9897954845823353163312659389373346814356940543344931215485999769079990220369053199892,-9897954845823353163312659389373346814356940543344931215485999768979112388958311224618⟩
def b152 : Box := ⟨281196670227700467369844035090569077309993231080164488335008508132855326439216944415,281196670227700467369844035090569077309993231080164488335008508134281596501161611482⟩
def b153 : Box := ⟨709676228997756025517746817080057390333289418252146268998601954010277009833080722826,709676228997756025517746817080057390333289418252146268998601954014063170612897149489⟩
def b154 : Box := ⟨1419352457995512051035493634160114780666578836504292537997203908020554019666161445652,1419352457995512051035493634160114780666578836504292537997203908028126341225794298978⟩
def b155 : Box := ⟨1791060859990447452294758778215987305366368557092438796108287682679907500075845750047,1791060859990447452294758778215987305366368557092438796108287682689933792788310709841⟩
def b156 : Box := ⟨-281196670227700467369844035090569077309993231080164488335008508134281596501161611482,-281196670227700467369844035090569077309993231080164488335008508132855326439216944415⟩
def b157 : Box := ⟨-1419352457995512051035493634160114780666578836504292537997203908028126341225794298978,-1419352457995512051035493634160114780666578836504292537997203908020554019666161445652⟩
def b158 : Box := ⟨-1791060859990447452294758778215987305366368557092438796108287682689933792788310709841,-1791060859990447452294758778215987305366368557092438796108287682679907500075845750047⟩
def b159 : Box := ⟨-1138155787767811583665649599069545703356585605424128049662195399895271014786577354563,-1138155787767811583665649599069545703356585605424128049662195399886272423164999834170⟩
def b160 : Box := ⟨-371708401994935401259265144055872524699789720588146258111083774669379773122149264189,-371708401994935401259265144055872524699789720588146258111083774651781158850051451069⟩
def b161 : Box := ⟨281196670227700467369844035090569077309993231080164488335008508132855326439216944415,281196670227700467369844035090569077309993231080164488335008508134281596501161611482⟩
def b162 : Box := ⟨1138155787767811583665649599069545703356585605424128049662195399886272423164999834170,1138155787767811583665649599069545703356585605424128049662195399895271014786577354563⟩
def b163 : Box := ⟨371708401994935401259265144055872524699789720588146258111083774651781158850051451069,371708401994935401259265144055872524699789720588146258111083774669379773122149264189⟩
def b164 : Box := ⟨2746463093809231507788399666322170318697345512342337563186850669013060446186906377141,2746463093809231507788399666322170318697345512342337563186850669027591288457860050832⟩
def b165 : Box := ⟨-24771604054266146693785642679718216180542084058491257588480315572426725327389406718328,-24771604054266146693785642679718216180542084058491257588480315572297893562465205064178⟩
def b166 : Box := ⟨36126622865978178958922268122291466332918845232416113796204083619770136839817135817326,36126622865978178958922268122291466332918845232416113796204083619999635659032571605928⟩
def b167 : Box := ⟨-11689015705813800615607418167589334119723309100437370011594287451769924013157363909733,-11689015705813800615607418167589334119723309100437370011594287451659019889034156974665⟩
def b754 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292232700162200312987364762831827⟩
def b755 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b789 : Box := ⟨-9278618673660022550542305996303052755146121687565532458877910304532065420431350293908,-9278618673660022550542305996303052755146121687565532458877910304444030884164649787884⟩
def b790 : Box := ⟨26848004192318156408379962125988413577772723544850581337326173315238071419385785523418,26848004192318156408379962125988413577772723544850581337326173315555604774867921818044⟩
def b791 : Box := ⟨21311665525904293486199313703053941415058359991201012975553554590701177691516252059655,21311665525904293486199313703053941415058359991201012975553554590953232355128439727258⟩
def b792 : Box := ⟨-3459938528361853207586328976664274765483724067290244612926760981725547635873154658673,-3459938528361853207586328976664274765483724067290244612926760981344661207336765336920⟩
def b793 : Box := ⟨-2746463093809231507788399666322170318697345512342337563187105949983567521456257584900,-2746463093809231507788399666322170318697345512342337563187105949681223849644468519757⟩
def b794 : Box := ⟨-255280970507075269351207759,-255280653632561186608468925⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : (F x).eval x.u<0 := by
  rw [evalF]
  exact negative_of_box (c794 h) (by decide +kernel)
end RightFLow
namespace RightFHigh

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b99 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b100 : Box := ⟨-180772805182086138856750634149129908278065287215855593147318814153106421357274288849209,-180772805182086138856750634149129908278065287215855593147318814153022343448612970411018⟩
def b101 : Box := ⟨-641439512967991565412884835649704822406053862086611783506388760230670283255211666084465,-641439512967991565412884835649704822406053862086611783506388760229799341516661564927350⟩
def b102 : Box := ⟨411630187317501354100173120974345585117438467045563233554908759256892937754593938303141,411630187317501354100173120974345585117438467045563233554908759256977015662453427327396⟩
def b103 : Box := ⟨-161970402163946897133464326115469337459113686874739857853097469361162789376585462917701,-161970402163946897133464326115469337459113686874739857853097469361129705942637786054718⟩
def b104 : Box := ⟨161970402163946897133464326115469337459113686874739857853097469361129705942637786054718,161970402163946897133464326115469337459113686874739857853097469361162789376585462917701⟩
def b105 : Box := ⟨-479469110804044668279420509534235484946940175211871925653291290869540577312573880029747,-479469110804044668279420509534235484946940175211871925653291290868636552140076102009649⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114410825819363282102542463107839495490434486927750886560356964,-5753629329648536019353046114410825819363282102542463107839495490423638625680913224115788⟩
def b108 : Box := ⟨-668396116236776124535474520830094459731671855292817487042275188306890583811424057306280,-668396116236776124535474520830094459731671855292817487042275188305995578190178611610108⟩
def b109 : Box := ⟨-1738033409359524406580236750550764500527683751386538018110239986454425211157209678930,-1738033409359524406580236750550764500527683751386538018110239986451148199317868701585⟩
def b110 : Box := ⟨11616947807056689759467612049655471487608758470268447212402721135934898615259460986156,11616947807056689759467612049655471487608758470268447212402721135972357531835127032100⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049655471487608758470268447212402721135972357531835127032100,-11616947807056689759467612049655471487608758470268447212402721135934898615259460986156⟩
def b113 : Box := ⟨13383052192943310240532387950344528512391241529731552787597278864027642468164872967900,13383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b114 : Box := ⟨-775387012794595598372818056910768411638761546822620774503522336380563982688731243969505,-775387012794595598372818056910768411638761546822620774503522336380059515241574309823974⟩
def b115 : Box := ⟨305103343157316503437581606383358747837322262645723189900134224700377640233900584359780,305103343157316503437581606383358747837322262645723189900134224700576140761947808522500⟩
def b116 : Box := ⟨-5302798037146997241558607309263348075645275528618909519098740901359267002382273818884,-5302798037146997241558607309263348075645275528618909519098740901345818724209567598301⟩
def b117 : Box := ⟨5302798037146997241558607309263348075645275528618909519098740901345818724209567598301,5302798037146997241558607309263348075645275528618909519098740901359267002382273818884⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051308829765123065908873532890182481486045968675093145345208,376739625364997291799653758051308829765123065908873532890182481486214124490812123393718⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-1506958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b124 : Box := ⟨-906958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-906958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b125 : Box := ⟨19977741459010027331799978737591973702717721223809273325224245280281011423589389253639,19977741459010027331799978737591973702717721223809273325224245280340593379690579862344⟩
def b126 : Box := ⟨50419260694096681527145571714181241537039727930061582502596283404067763353792281272174,50419260694096681527145571714181241537039727930061582502596283404231390316348372809267⟩
def b127 : Box := ⟨-48094177613158125877848271094787806356999231723523636186304535713206771504468676536070,-48094177613158125877848271094787806356999231723523636186304535713049133349100151424753⟩
def b128 : Box := ⟨2325083080938555649297300619393435180040496206537946316291747690860991849323604736104,2325083080938555649297300619393435180040496206537946316291747691182256967248221384514⟩
def b129 : Box := ⟨-121378729618726864665387959154657795073811462541857013284801460432534952956950257154001,-121378729618726864665387959154657795073811462541857013284801460432105198606179887281299⟩
def b130 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b131 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b132 : Box := ⟨-186044729601560090250529578406260979702521036747898820128799493052246070396082456960755,-186044729601560090250529578406260979702521036747898820128799493051840727370298351288090⟩
def b133 : Box := ⟨66991083063771781234438919870996619808750070412579753160289780310488031380596315518603,66991083063771781234438919870996619808750070412579753160289780311001863639226174415560⟩
def b134 : Box := ⟨-376739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-376739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b135 : Box := ⟨-76739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-76739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513088297651230659088735328901824814862141244908121233937180,-767396253649972917996537580513088297651230659088735328901824814860459686750931453452080⟩
def b138 : Box := ⟨-13031077428951366770441686684327916849623866102506892292100895579437733486706869939263,-13031077428951366770441686684327916849623866102506892292100895579409179119333557735376⟩
def b139 : Box := ⟨-2603314958079315137616591290239714665858767997775052296930949870943815550719763427208,-2603314958079315137616591290239714665858767997775052296930949870930346862197437241327⟩
def b140 : Box := ⟨24243632766862498992080519439931354013860790420550884839362005201635653887633418161321,24243632766862498992080519439931354013860790420550884839362005201741598346745314060685⟩
def b141 : Box := ⟨-8729659904533226333302223178637729157114351178847347687689915417186494803126288987948,-8729659904533226333302223178637729157114351178847347687689915417100408043683912306744⟩
def b142 : Box := ⟨-94697201962853002758441392690736651924354724471381090480901259098654181275790432401699,-94697201962853002758441392690736651924354724471381090480901259098640732997617726181116⟩
def b143 : Box := ⟨113383052192943310240532387950344528512391241529731552787597278864027642468164872967900,113383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b144 : Box := ⟨2465266423581531040418555631231601241387352281262173074851842160880205119747689432726,2465266423581531040418555631231601241387352281262173074851842160893309691956698439350⟩
def b145 : Box := ⟨-2951717957665770139832849949625160266615430659634435293001073849356842266811901179325,-2951717957665770139832849949625160266615430659634435293001073849340595883096578348742⟩
def b146 : Box := ⟨-22958041884368188137618442329162601617283239004280950345141437122956155483742505373173,-22958041884368188137618442329162601617283239004280950345141437122852568694155204069999⟩
def b147 : Box := ⟨-25909759842033958277451292278787761883898669663915385638142510972312997750554406552498,-25909759842033958277451292278787761883898669663915385638142510972193164577251782418741⟩
def b148 : Box := ⟨27488170793517213583633008762530819304454105124498950752928591015859082976455365090190,27488170793517213583633008762530819304454105124498950752928591015988287439998787363855⟩
def b149 : Box := ⟨8266743670466029974029994215704774503764950387329016785164408829259272704511719276067,8266743670466029974029994215704774503764950387329016785164408829341968445911634977884⟩
def b150 : Box := ⟨35754914463983243557663002978235593808219055511827967538092999845118355680967084366257,35754914463983243557663002978235593808219055511827967538092999845330255885910422341739⟩
def b151 : Box := ⟨-9897954845823353163312659389373346814356940543344931215485999769079990220369053199892,-9897954845823353163312659389373346814356940543344931215485999768979112388958311224618⟩
def b152 : Box := ⟨281196670227700467369844035090569077309993231080164488335008508132855326439216944415,281196670227700467369844035090569077309993231080164488335008508134281596501161611482⟩
def b153 : Box := ⟨709676228997756025517746817080057390333289418252146268998601954010277009833080722826,709676228997756025517746817080057390333289418252146268998601954014063170612897149489⟩
def b154 : Box := ⟨1419352457995512051035493634160114780666578836504292537997203908020554019666161445652,1419352457995512051035493634160114780666578836504292537997203908028126341225794298978⟩
def b155 : Box := ⟨1791060859990447452294758778215987305366368557092438796108287682679907500075845750047,1791060859990447452294758778215987305366368557092438796108287682689933792788310709841⟩
def b156 : Box := ⟨-281196670227700467369844035090569077309993231080164488335008508134281596501161611482,-281196670227700467369844035090569077309993231080164488335008508132855326439216944415⟩
def b157 : Box := ⟨-1419352457995512051035493634160114780666578836504292537997203908028126341225794298978,-1419352457995512051035493634160114780666578836504292537997203908020554019666161445652⟩
def b158 : Box := ⟨-1791060859990447452294758778215987305366368557092438796108287682689933792788310709841,-1791060859990447452294758778215987305366368557092438796108287682679907500075845750047⟩
def b159 : Box := ⟨-1138155787767811583665649599069545703356585605424128049662195399895271014786577354563,-1138155787767811583665649599069545703356585605424128049662195399886272423164999834170⟩
def b160 : Box := ⟨-371708401994935401259265144055872524699789720588146258111083774669379773122149264189,-371708401994935401259265144055872524699789720588146258111083774651781158850051451069⟩
def b161 : Box := ⟨281196670227700467369844035090569077309993231080164488335008508132855326439216944415,281196670227700467369844035090569077309993231080164488335008508134281596501161611482⟩
def b162 : Box := ⟨1138155787767811583665649599069545703356585605424128049662195399886272423164999834170,1138155787767811583665649599069545703356585605424128049662195399895271014786577354563⟩
def b163 : Box := ⟨371708401994935401259265144055872524699789720588146258111083774651781158850051451069,371708401994935401259265144055872524699789720588146258111083774669379773122149264189⟩
def b164 : Box := ⟨2746463093809231507788399666322170318697345512342337563186850669013060446186906377141,2746463093809231507788399666322170318697345512342337563186850669027591288457860050832⟩
def b165 : Box := ⟨-24771604054266146693785642679718216180542084058491257588480315572426725327389406718328,-24771604054266146693785642679718216180542084058491257588480315572297893562465205064178⟩
def b166 : Box := ⟨36126622865978178958922268122291466332918845232416113796204083619770136839817135817326,36126622865978178958922268122291466332918845232416113796204083619999635659032571605928⟩
def b167 : Box := ⟨-11689015705813800615607418167589334119723309100437370011594287451769924013157363909733,-11689015705813800615607418167589334119723309100437370011594287451659019889034156974665⟩
def b754 : Box := ⟨79378956339712062309928991082191816116692342585118316292241516369831480143674528355857,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b755 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b789 : Box := ⟨-9278618673660022550542305996303052755146121687565532458878940832426729704159176350957,-9278618673660022550542305996303052755146121687565532458878940832338695167892475844933⟩
def b790 : Box := ⟨26848004192318156408379962125988413577772723544850581337325142787343407135657959466369,26848004192318156408379962125988413577772723544850581337325142787660940491140095760995⟩
def b791 : Box := ⟨21311665525904293486199313703053941415058359991201012975555103544208022807178710405098,21311665525904293486199313703053941415058359991201012975555103544460077470790898072700⟩
def b792 : Box := ⟨-3459938528361853207586328976664274765483724067290244612925212028218702520210696313230,-3459938528361853207586328976664274765483724067290244612925212027837816091674306991478⟩
def b793 : Box := ⟨-2746463093809231507788399666322170318697345512342337563186181442220217628511424566272,-2746463093809231507788399666322170318697345512342337563186181441917873956699635501130⟩
def b794 : Box := ⟨669226792842817675481810869,669227109717331758224549702⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c139 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  mul_sound (c:=b156) (c32 (x:=x)) (c152 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c32 (x:=x)) (c156 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  add_exact (c:=b164) (c144 (x:=x) h) (c161 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c789 {x : Inputs} (h : Domain x) : b789.covers (v789 x) :=
  mul_sound (c:=b789) (c167 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c790 {x : Inputs} (h : Domain x) : b790.covers (v790 x) :=
  add_exact (c:=b790) (c166 (x:=x) h) (c789 (x:=x) h) (by decide +kernel)
private theorem c791 {x : Inputs} (h : Domain x) : b791.covers (v791 x) :=
  mul_sound (c:=b791) (c754 (x:=x) h) (c790 (x:=x) h) (by decide +kernel)
private theorem c792 {x : Inputs} (h : Domain x) : b792.covers (v792 x) :=
  add_exact (c:=b792) (c165 (x:=x) h) (c791 (x:=x) h) (by decide +kernel)
private theorem c793 {x : Inputs} (h : Domain x) : b793.covers (v793 x) :=
  mul_sound (c:=b793) (c754 (x:=x) h) (c792 (x:=x) h) (by decide +kernel)
private theorem c794 {x : Inputs} (h : Domain x) : b794.covers (v794 x) :=
  add_exact (c:=b794) (c164 (x:=x) h) (c793 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<(F x).eval x.u := by
  rw [evalF]
  exact positive_of_box (c794 h) (by decide +kernel)
end RightFHigh
namespace RightFSlope

def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b5 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b9 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b10 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b11 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b12 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b13 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b14 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b15 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b16 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b17 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b18 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b22 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b23 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b24 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b25 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b26 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b27 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b28 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b29 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b30 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b31 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b32 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b33 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b42 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b43 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b44 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b45 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b46 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b47 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b48 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b49 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b50 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b51 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b52 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b53 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b54 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b55 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b56 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b57 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b58 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b59 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b60 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b61 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b62 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b63 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b64 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b65 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b68 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b70 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b71 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b72 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b73 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b74 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b75 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b76 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b77 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b82 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b88 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b91 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b98 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b99 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b100 : Box := ⟨-180772805182086138856750634149129908278065287215855593147318814153106421357274288849209,-180772805182086138856750634149129908278065287215855593147318814153022343448612970411018⟩
def b101 : Box := ⟨-641439512967991565412884835649704822406053862086611783506388760230670283255211666084465,-641439512967991565412884835649704822406053862086611783506388760229799341516661564927350⟩
def b102 : Box := ⟨411630187317501354100173120974345585117438467045563233554908759256892937754593938303141,411630187317501354100173120974345585117438467045563233554908759256977015662453427327396⟩
def b103 : Box := ⟨-161970402163946897133464326115469337459113686874739857853097469361162789376585462917701,-161970402163946897133464326115469337459113686874739857853097469361129705942637786054718⟩
def b104 : Box := ⟨161970402163946897133464326115469337459113686874739857853097469361129705942637786054718,161970402163946897133464326115469337459113686874739857853097469361162789376585462917701⟩
def b105 : Box := ⟨-479469110804044668279420509534235484946940175211871925653291290869540577312573880029747,-479469110804044668279420509534235484946940175211871925653291290868636552140076102009649⟩
def b106 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b107 : Box := ⟨-5753629329648536019353046114410825819363282102542463107839495490434486927750886560356964,-5753629329648536019353046114410825819363282102542463107839495490423638625680913224115788⟩
def b108 : Box := ⟨-668396116236776124535474520830094459731671855292817487042275188306890583811424057306280,-668396116236776124535474520830094459731671855292817487042275188305995578190178611610108⟩
def b109 : Box := ⟨-1738033409359524406580236750550764500527683751386538018110239986454425211157209678930,-1738033409359524406580236750550764500527683751386538018110239986451148199317868701585⟩
def b110 : Box := ⟨11616947807056689759467612049655471487608758470268447212402721135934898615259460986156,11616947807056689759467612049655471487608758470268447212402721135972357531835127032100⟩
def b111 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b112 : Box := ⟨-11616947807056689759467612049655471487608758470268447212402721135972357531835127032100,-11616947807056689759467612049655471487608758470268447212402721135934898615259460986156⟩
def b113 : Box := ⟨13383052192943310240532387950344528512391241529731552787597278864027642468164872967900,13383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b114 : Box := ⟨-775387012794595598372818056910768411638761546822620774503522336380563982688731243969505,-775387012794595598372818056910768411638761546822620774503522336380059515241574309823974⟩
def b115 : Box := ⟨305103343157316503437581606383358747837322262645723189900134224700377640233900584359780,305103343157316503437581606383358747837322262645723189900134224700576140761947808522500⟩
def b116 : Box := ⟨-5302798037146997241558607309263348075645275528618909519098740901359267002382273818884,-5302798037146997241558607309263348075645275528618909519098740901345818724209567598301⟩
def b117 : Box := ⟨5302798037146997241558607309263348075645275528618909519098740901345818724209567598301,5302798037146997241558607309263348075645275528618909519098740901359267002382273818884⟩
def b120 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b121 : Box := ⟨376739625364997291799653758051308829765123065908873532890182481486045968675093145345208,376739625364997291799653758051308829765123065908873532890182481486214124490812123393718⟩
def b122 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b123 : Box := ⟨-1506958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-1506958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b124 : Box := ⟨-906958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-906958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b125 : Box := ⟨19977741459010027331799978737591973702717721223809273325224245280281011423589389253639,19977741459010027331799978737591973702717721223809273325224245280340593379690579862344⟩
def b126 : Box := ⟨50419260694096681527145571714181241537039727930061582502596283404067763353792281272174,50419260694096681527145571714181241537039727930061582502596283404231390316348372809267⟩
def b127 : Box := ⟨-48094177613158125877848271094787806356999231723523636186304535713206771504468676536070,-48094177613158125877848271094787806356999231723523636186304535713049133349100151424753⟩
def b128 : Box := ⟨2325083080938555649297300619393435180040496206537946316291747690860991849323604736104,2325083080938555649297300619393435180040496206537946316291747691182256967248221384514⟩
def b129 : Box := ⟨-121378729618726864665387959154657795073811462541857013284801460432534952956950257154001,-121378729618726864665387959154657795073811462541857013284801460432105198606179887281299⟩
def b130 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b131 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b132 : Box := ⟨-186044729601560090250529578406260979702521036747898820128799493052246070396082456960755,-186044729601560090250529578406260979702521036747898820128799493051840727370298351288090⟩
def b133 : Box := ⟨66991083063771781234438919870996619808750070412579753160289780310488031380596315518603,66991083063771781234438919870996619808750070412579753160289780311001863639226174415560⟩
def b134 : Box := ⟨-376739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-376739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b135 : Box := ⟨-76739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-76739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b136 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b137 : Box := ⟨-767396253649972917996537580513088297651230659088735328901824814862141244908121233937180,-767396253649972917996537580513088297651230659088735328901824814860459686750931453452080⟩
def b138 : Box := ⟨-13031077428951366770441686684327916849623866102506892292100895579437733486706869939263,-13031077428951366770441686684327916849623866102506892292100895579409179119333557735376⟩
def b139 : Box := ⟨-2603314958079315137616591290239714665858767997775052296930949870943815550719763427208,-2603314958079315137616591290239714665858767997775052296930949870930346862197437241327⟩
def b140 : Box := ⟨24243632766862498992080519439931354013860790420550884839362005201635653887633418161321,24243632766862498992080519439931354013860790420550884839362005201741598346745314060685⟩
def b141 : Box := ⟨-8729659904533226333302223178637729157114351178847347687689915417186494803126288987948,-8729659904533226333302223178637729157114351178847347687689915417100408043683912306744⟩
def b142 : Box := ⟨-94697201962853002758441392690736651924354724471381090480901259098654181275790432401699,-94697201962853002758441392690736651924354724471381090480901259098640732997617726181116⟩
def b143 : Box := ⟨113383052192943310240532387950344528512391241529731552787597278864027642468164872967900,113383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b145 : Box := ⟨-2951717957665770139832849949625160266615430659634435293001073849356842266811901179325,-2951717957665770139832849949625160266615430659634435293001073849340595883096578348742⟩
def b146 : Box := ⟨-22958041884368188137618442329162601617283239004280950345141437122956155483742505373173,-22958041884368188137618442329162601617283239004280950345141437122852568694155204069999⟩
def b147 : Box := ⟨-25909759842033958277451292278787761883898669663915385638142510972312997750554406552498,-25909759842033958277451292278787761883898669663915385638142510972193164577251782418741⟩
def b148 : Box := ⟨27488170793517213583633008762530819304454105124498950752928591015859082976455365090190,27488170793517213583633008762530819304454105124498950752928591015988287439998787363855⟩
def b149 : Box := ⟨8266743670466029974029994215704774503764950387329016785164408829259272704511719276067,8266743670466029974029994215704774503764950387329016785164408829341968445911634977884⟩
def b150 : Box := ⟨35754914463983243557663002978235593808219055511827967538092999845118355680967084366257,35754914463983243557663002978235593808219055511827967538092999845330255885910422341739⟩
def b151 : Box := ⟨-9897954845823353163312659389373346814356940543344931215485999769079990220369053199892,-9897954845823353163312659389373346814356940543344931215485999768979112388958311224618⟩
def b152 : Box := ⟨281196670227700467369844035090569077309993231080164488335008508132855326439216944415,281196670227700467369844035090569077309993231080164488335008508134281596501161611482⟩
def b153 : Box := ⟨709676228997756025517746817080057390333289418252146268998601954010277009833080722826,709676228997756025517746817080057390333289418252146268998601954014063170612897149489⟩
def b154 : Box := ⟨1419352457995512051035493634160114780666578836504292537997203908020554019666161445652,1419352457995512051035493634160114780666578836504292537997203908028126341225794298978⟩
def b155 : Box := ⟨1791060859990447452294758778215987305366368557092438796108287682679907500075845750047,1791060859990447452294758778215987305366368557092438796108287682689933792788310709841⟩
def b157 : Box := ⟨-1419352457995512051035493634160114780666578836504292537997203908028126341225794298978,-1419352457995512051035493634160114780666578836504292537997203908020554019666161445652⟩
def b158 : Box := ⟨-1791060859990447452294758778215987305366368557092438796108287682689933792788310709841,-1791060859990447452294758778215987305366368557092438796108287682679907500075845750047⟩
def b159 : Box := ⟨-1138155787767811583665649599069545703356585605424128049662195399895271014786577354563,-1138155787767811583665649599069545703356585605424128049662195399886272423164999834170⟩
def b160 : Box := ⟨-371708401994935401259265144055872524699789720588146258111083774669379773122149264189,-371708401994935401259265144055872524699789720588146258111083774651781158850051451069⟩
def b162 : Box := ⟨1138155787767811583665649599069545703356585605424128049662195399886272423164999834170,1138155787767811583665649599069545703356585605424128049662195399895271014786577354563⟩
def b163 : Box := ⟨371708401994935401259265144055872524699789720588146258111083774651781158850051451069,371708401994935401259265144055872524699789720588146258111083774669379773122149264189⟩
def b165 : Box := ⟨-24771604054266146693785642679718216180542084058491257588480315572426725327389406718328,-24771604054266146693785642679718216180542084058491257588480315572297893562465205064178⟩
def b166 : Box := ⟨36126622865978178958922268122291466332918845232416113796204083619770136839817135817326,36126622865978178958922268122291466332918845232416113796204083619999635659032571605928⟩
def b167 : Box := ⟨-11689015705813800615607418167589334119723309100437370011594287451769924013157363909733,-11689015705813800615607418167589334119723309100437370011594287451659019889034156974665⟩
def b754 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b755 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b763 : Box := ⟨158757912679424124619857982164383632233384685170236632584465400324400625974729525663654,158757912679424124619857982164383632233384685170236632584483032739662960287349056711714⟩
def b766 : Box := ⟨63010187095819138089425087713404704744519908334801770876758394053023832099663222903193,63010187095819138089425087713404704744519908334801770876772390480236557179773109470699⟩
def b767 : Box := ⟨63010187095819138089425087713404704744519908334801770876758394053023832099663222903193,63010187095819138089425087713404704744519908334801770876772390480236557179773109470699⟩
def b768 : Box := ⟨126020374191638276178850175426809409489039816669603541753516788106047664199326445806386,126020374191638276178850175426809409489039816669603541753544780960473114359546218941398⟩
def b769 : Box := ⟨63010187095819138089425087713404704744519908334801770876758394053023832099663222903193,63010187095819138089425087713404704744519908334801770876772390480236557179773109470699⟩
def b770 : Box := ⟨189030561287457414268275263140214114233559725004405312630275182159071496298989668709579,189030561287457414268275263140214114233559725004405312630317171440709671539319328412097⟩
def b795 : Box := ⟨57353872383594506452698022517990638060610579274687436396845304871643875575872073453991,57353872383594506452698022517990638060610579274687436396851674868172209804974018474100⟩
def b796 : Box := ⟨32582268329328359758912379838272421880068495216196178808364989299217150248482666735663,32582268329328359758912379838272421880068495216196178808371359295874316242508813409922⟩
def b797 : Box := ⟨-22095811997678879220449092667824132845740788938428115668612201669087724983409370021124,-22095811997678879220449092667824132845740788938428115668607293535152637600938317473945⟩
def b798 : Box := ⟨10486456331649480538463287170448289034327706277768063139752787630129425265073296714539,10486456331649480538463287170448289034327706277768063139764065760721678641570495935977⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
  u : b754.covers x.u
  v : b755.covers x.v
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c754 {x : Inputs} (h : Domain x) : b754.covers (v754 x) := h.u
private theorem c755 {x : Inputs} (h : Domain x) : b755.covers (v755 x) := h.v
private theorem c5 {x : Inputs} : b5.covers (v5 x) :=
  const_exact (b:=b5) (n:=42) (d:=1) (by decide +kernel)
private theorem c6 {x : Inputs} (h : Domain x) : b6.covers (v6 x) :=
  mul_sound (c:=b6) (c0 (x:=x) h) (c5 (x:=x)) (by decide +kernel)
private theorem c7 {x : Inputs} : b7.covers (v7 x) :=
  const_exact (b:=b7) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  add_exact (c:=b8) (c6 (x:=x) h) (c7 (x:=x)) (by decide +kernel)
private theorem c9 {x : Inputs} (h : Domain x) : b9.covers (v9 x) :=
  mul_sound (c:=b9) (c0 (x:=x) h) (c8 (x:=x) h) (by decide +kernel)
private theorem c10 {x : Inputs} : b10.covers (v10 x) :=
  const_exact (b:=b10) (n:=56) (d:=1) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  add_exact (c:=b11) (c9 (x:=x) h) (c10 (x:=x)) (by decide +kernel)
private theorem c12 {x : Inputs} (h : Domain x) : b12.covers (v12 x) :=
  mul_sound (c:=b12) (c0 (x:=x) h) (c11 (x:=x) h) (by decide +kernel)
private theorem c13 {x : Inputs} : b13.covers (v13 x) :=
  const_exact (b:=b13) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  add_exact (c:=b14) (c12 (x:=x) h) (c13 (x:=x)) (by decide +kernel)
private theorem c15 {x : Inputs} (h : Domain x) : b15.covers (v15 x) :=
  mul_sound (c:=b15) (c0 (x:=x) h) (c14 (x:=x) h) (by decide +kernel)
private theorem c16 {x : Inputs} : b16.covers (v16 x) :=
  const_exact (b:=b16) (n:=1) (d:=1) (by decide +kernel)
private theorem c17 {x : Inputs} (h : Domain x) : b17.covers (v17 x) :=
  add_exact (c:=b17) (c15 (x:=x) h) (c16 (x:=x)) (by decide +kernel)
private theorem c18 {x : Inputs} : b18.covers (v18 x) :=
  const_exact (b:=b18) (n:=132) (d:=1) (by decide +kernel)
private theorem c19 {x : Inputs} (h : Domain x) : b19.covers (v19 x) :=
  mul_sound (c:=b19) (c0 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c20 {x : Inputs} : b20.covers (v20 x) :=
  const_exact (b:=b20) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  add_exact (c:=b21) (c19 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c22 {x : Inputs} (h : Domain x) : b22.covers (v22 x) :=
  mul_sound (c:=b22) (c0 (x:=x) h) (c21 (x:=x) h) (by decide +kernel)
private theorem c23 {x : Inputs} : b23.covers (v23 x) :=
  const_exact (b:=b23) (n:=300) (d:=1) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  add_exact (c:=b24) (c22 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c25 {x : Inputs} (h : Domain x) : b25.covers (v25 x) :=
  mul_sound (c:=b25) (c0 (x:=x) h) (c24 (x:=x) h) (by decide +kernel)
private theorem c26 {x : Inputs} : b26.covers (v26 x) :=
  const_exact (b:=b26) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  add_exact (c:=b27) (c25 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c28 {x : Inputs} (h : Domain x) : b28.covers (v28 x) :=
  mul_sound (c:=b28) (c0 (x:=x) h) (c27 (x:=x) h) (by decide +kernel)
private theorem c29 {x : Inputs} : b29.covers (v29 x) :=
  const_exact (b:=b29) (n:=20) (d:=1) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  add_exact (c:=b30) (c28 (x:=x) h) (c29 (x:=x)) (by decide +kernel)
private theorem c31 {x : Inputs} (h : Domain x) : b31.covers (v31 x) :=
  mul_sound (c:=b31) (c0 (x:=x) h) (c30 (x:=x) h) (by decide +kernel)
private theorem c32 {x : Inputs} : b32.covers (v32 x) :=
  const_exact (b:=b32) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  add_exact (c:=b33) (c31 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  mul_sound (c:=b42) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  mul_sound (c:=b43) (c17 (x:=x) h) (c26 (x:=x)) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c10 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  neg_exact (c:=b45) (c44 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  add_exact (c:=b46) (c43 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c42 (x:=x) h) (c46 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  mul_sound (c:=b48) (c0 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  mul_sound (c:=b49) (c17 (x:=x) h) (c23 (x:=x)) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c7 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  neg_exact (c:=b51) (c50 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  add_exact (c:=b52) (c49 (x:=x) h) (c51 (x:=x) h) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c48 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  mul_sound (c:=b54) (c42 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  mul_sound (c:=b55) (c17 (x:=x) h) (c20 (x:=x)) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  mul_sound (c:=b56) (c5 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  neg_exact (c:=b57) (c56 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  add_exact (c:=b58) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c54 (x:=x) h) (c58 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c0 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  mul_sound (c:=b61) (c17 (x:=x) h) (c18 (x:=x)) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c60 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  add_exact (c:=b64) (c53 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c47 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c68 {x : Inputs} (h : Domain x) : b68.covers (v68 x) :=
  inv_exact (c:=b68) (c62 (x:=x) h) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c65 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  mul_sound (c:=b71) (c64 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  mul_sound (c:=b72) (c63 (x:=x) h) (c68 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  add_exact (c:=b73) (c1 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  mul_sound (c:=b74) (c1 (x:=x) h) (c73 (x:=x) h) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  add_exact (c:=b75) (c71 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  mul_sound (c:=b76) (c1 (x:=x) h) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c70 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} : b82.covers (v82 x) :=
  const_exact (b:=b82) (n:=6) (d:=1) (by decide +kernel)
private theorem c88 {x : Inputs} : b88.covers (v88 x) :=
  const_exact (b:=b88) (n:=2) (d:=1) (by decide +kernel)
private theorem c91 {x : Inputs} : b91.covers (v91 x) :=
  const_exact (b:=b91) (n:=3) (d:=1) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  neg_exact (c:=b99) (c2 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  add_exact (c:=b100) (c73 (x:=x) h) (c99 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c98 (x:=x) h) (c100 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  add_exact (c:=b102) (c2 (x:=x) h) (c82 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  mul_sound (c:=b103) (c77 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  neg_exact (c:=b104) (c103 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  add_exact (c:=b105) (c101 (x:=x) h) (c104 (x:=x) h) (by decide +kernel)
private theorem c106 {x : Inputs} : b106.covers (v106 x) :=
  const_exact (b:=b106) (n:=12) (d:=1) (by decide +kernel)
private theorem c107 {x : Inputs} (h : Domain x) : b107.covers (v107 x) :=
  mul_sound (c:=b107) (c105 (x:=x) h) (c106 (x:=x)) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c2 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c107 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c108 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} : b111.covers (v111 x) :=
  const_exact (b:=b111) (n:=1) (d:=4) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  neg_exact (c:=b112) (c110 (x:=x) h) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  add_exact (c:=b113) (c111 (x:=x)) (c112 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  mul_sound (c:=b114) (c2 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  mul_sound (c:=b115) (c77 (x:=x) h) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c109 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  neg_exact (c:=b117) (c116 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} : b120.covers (v120 x) :=
  const_exact (b:=b120) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c2 (x:=x) h) (c120 (x:=x)) (by decide +kernel)
private theorem c122 {x : Inputs} : b122.covers (v122 x) :=
  const_exact (b:=b122) (n:=8) (d:=1) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c2 (x:=x) h) (c122 (x:=x)) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c82 (x:=x)) (c123 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  mul_sound (c:=b125) (c117 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  mul_sound (c:=b126) (c113 (x:=x) h) (c121 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  mul_sound (c:=b127) (c117 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  add_exact (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  mul_sound (c:=b129) (c113 (x:=x) h) (c124 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  mul_sound (c:=b130) (c32 (x:=x)) (c99 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  mul_sound (c:=b131) (c2 (x:=x) h) (c32 (x:=x)) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  add_exact (c:=b132) (c128 (x:=x) h) (c130 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  add_exact (c:=b133) (c129 (x:=x) h) (c131 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c2 (x:=x) h) (c88 (x:=x)) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  add_exact (c:=b135) (c91 (x:=x)) (c134 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} : b136.covers (v136 x) :=
  const_exact (b:=b136) (n:=10) (d:=1) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  mul_sound (c:=b137) (c135 (x:=x) h) (c136 (x:=x)) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  inv_exact (c:=b138) (c137 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  mul_sound (c:=b139) (c125 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c132 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c133 (x:=x) h) (c138 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  add_exact (c:=b142) (c32 (x:=x)) (c117 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  add_exact (c:=b143) (c16 (x:=x)) (c113 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c139 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c140 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c145 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  mul_sound (c:=b148) (c140 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  mul_sound (c:=b149) (c141 (x:=x) h) (c142 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  add_exact (c:=b150) (c148 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  mul_sound (c:=b151) (c141 (x:=x) h) (c143 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c117 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  mul_sound (c:=b153) (c113 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c153 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c113 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  mul_sound (c:=b157) (c32 (x:=x)) (c154 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c32 (x:=x)) (c155 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  add_exact (c:=b159) (c152 (x:=x) h) (c157 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c154 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  mul_sound (c:=b162) (c32 (x:=x)) (c159 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c32 (x:=x)) (c160 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c147 (x:=x) h) (c162 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  add_exact (c:=b166) (c150 (x:=x) h) (c163 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  add_exact (c:=b167) (c151 (x:=x) h) (c158 (x:=x) h) (by decide +kernel)
private theorem c763 {x : Inputs} (h : Domain x) : b763.covers (v763 x) :=
  add_exact (c:=b763) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c766 {x : Inputs} (h : Domain x) : b766.covers (v766 x) :=
  mul_sound (c:=b766) (c755 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c767 {x : Inputs} (h : Domain x) : b767.covers (v767 x) :=
  mul_sound (c:=b767) (c754 (x:=x) h) (c755 (x:=x) h) (by decide +kernel)
private theorem c768 {x : Inputs} (h : Domain x) : b768.covers (v768 x) :=
  add_exact (c:=b768) (c766 (x:=x) h) (c767 (x:=x) h) (by decide +kernel)
private theorem c769 {x : Inputs} (h : Domain x) : b769.covers (v769 x) :=
  mul_sound (c:=b769) (c754 (x:=x) h) (c754 (x:=x) h) (by decide +kernel)
private theorem c770 {x : Inputs} (h : Domain x) : b770.covers (v770 x) :=
  add_exact (c:=b770) (c768 (x:=x) h) (c769 (x:=x) h) (by decide +kernel)
private theorem c795 {x : Inputs} (h : Domain x) : b795.covers (v795 x) :=
  mul_sound (c:=b795) (c166 (x:=x) h) (c763 (x:=x) h) (by decide +kernel)
private theorem c796 {x : Inputs} (h : Domain x) : b796.covers (v796 x) :=
  add_exact (c:=b796) (c165 (x:=x) h) (c795 (x:=x) h) (by decide +kernel)
private theorem c797 {x : Inputs} (h : Domain x) : b797.covers (v797 x) :=
  mul_sound (c:=b797) (c167 (x:=x) h) (c770 (x:=x) h) (by decide +kernel)
private theorem c798 {x : Inputs} (h : Domain x) : b798.covers (v798 x) :=
  add_exact (c:=b798) (c796 (x:=x) h) (c797 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<slopeF x := by
  rw [slopeF_eq]
  exact positive_of_box (c798 h) (by decide +kernel)
end RightFSlope
end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullQLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullQHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullQSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullPLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullPHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullPSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullFLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullFHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullFSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftQLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftQHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftQSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftPLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftPHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftPSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftFLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftFHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.LeftFSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightQLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightQHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightQSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightPLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightPHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightPSlope.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightFLow.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightFHigh.sign
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightFSlope.sign
