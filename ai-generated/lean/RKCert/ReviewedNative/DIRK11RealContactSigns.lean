module
public import RKCert.ReviewedNative.DIRK11IntegerTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace
namespace Contact

structure Inputs where
  z : ℝ
  a : ℝ
  p : ℝ
  r : ℝ

def v0 (x : Inputs) := x.z
def v1 (x : Inputs) := x.a
def v2 (x : Inputs) := x.p
def v3 (x : Inputs) := x.r
noncomputable def v4 (_:Inputs) : ℝ := ((42:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v5 (x:Inputs) : ℝ := v0 x*v4 x
noncomputable def v6 (_:Inputs) : ℝ := ((-84:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v7 (x:Inputs) : ℝ := v5 x+v6 x
noncomputable def v8 (x:Inputs) : ℝ := v0 x*v7 x
noncomputable def v9 (_:Inputs) : ℝ := ((56:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v10 (x:Inputs) : ℝ := v8 x+v9 x
noncomputable def v11 (x:Inputs) : ℝ := v0 x*v10 x
noncomputable def v12 (_:Inputs) : ℝ := ((-14:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v13 (x:Inputs) : ℝ := v11 x+v12 x
noncomputable def v14 (x:Inputs) : ℝ := v0 x*v13 x
noncomputable def v15 (_:Inputs) : ℝ := ((1:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v16 (x:Inputs) : ℝ := v14 x+v15 x
noncomputable def v17 (_:Inputs) : ℝ := ((132:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v18 (x:Inputs) : ℝ := v0 x*v17 x
noncomputable def v19 (_:Inputs) : ℝ := ((-330:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v20 (x:Inputs) : ℝ := v18 x+v19 x
noncomputable def v21 (x:Inputs) : ℝ := v0 x*v20 x
noncomputable def v22 (_:Inputs) : ℝ := ((300:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v23 (x:Inputs) : ℝ := v21 x+v22 x
noncomputable def v24 (x:Inputs) : ℝ := v0 x*v23 x
noncomputable def v25 (_:Inputs) : ℝ := ((-120:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v26 (x:Inputs) : ℝ := v24 x+v25 x
noncomputable def v27 (x:Inputs) : ℝ := v0 x*v26 x
noncomputable def v28 (_:Inputs) : ℝ := ((20:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v29 (x:Inputs) : ℝ := v27 x+v28 x
noncomputable def v30 (x:Inputs) : ℝ := v0 x*v29 x
noncomputable def v31 (_:Inputs) : ℝ := ((-1:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v32 (x:Inputs) : ℝ := v30 x+v31 x
noncomputable def v33 (x:Inputs) : ℝ := v0 x*v0 x
noncomputable def v34 (x:Inputs) : ℝ := v16 x*v25 x
noncomputable def v35 (x:Inputs) : ℝ := v9 x*v32 x
noncomputable def v36 (x:Inputs) : ℝ := -(v35 x)
noncomputable def v37 (x:Inputs) : ℝ := v34 x+v36 x
noncomputable def v38 (x:Inputs) : ℝ := v33 x*v37 x
noncomputable def v39 (x:Inputs) : ℝ := v0 x*v33 x
noncomputable def v40 (x:Inputs) : ℝ := v16 x*v22 x
noncomputable def v41 (x:Inputs) : ℝ := v6 x*v32 x
noncomputable def v42 (x:Inputs) : ℝ := -(v41 x)
noncomputable def v43 (x:Inputs) : ℝ := v40 x+v42 x
noncomputable def v44 (x:Inputs) : ℝ := v39 x*v43 x
noncomputable def v45 (x:Inputs) : ℝ := v33 x*v33 x
noncomputable def v46 (x:Inputs) : ℝ := v16 x*v19 x
noncomputable def v47 (x:Inputs) : ℝ := v4 x*v32 x
noncomputable def v48 (x:Inputs) : ℝ := -(v47 x)
noncomputable def v49 (x:Inputs) : ℝ := v46 x+v48 x
noncomputable def v50 (x:Inputs) : ℝ := v45 x*v49 x
noncomputable def v51 (x:Inputs) : ℝ := v0 x*v45 x
noncomputable def v52 (x:Inputs) : ℝ := v16 x*v17 x
noncomputable def v53 (x:Inputs) : ℝ := v51 x*v52 x
noncomputable def v54 (x:Inputs) : ℝ := v50 x+v53 x
noncomputable def v55 (x:Inputs) : ℝ := v44 x+v54 x
noncomputable def v56 (x:Inputs) : ℝ := v38 x+v55 x
noncomputable def v57 (x:Inputs) : ℝ := (v53 x)⁻¹
noncomputable def v58 (x:Inputs) : ℝ := v56 x*v57 x
noncomputable def v59 (x:Inputs) : ℝ := v55 x*v57 x
noncomputable def v60 (x:Inputs) : ℝ := v54 x*v57 x
noncomputable def v61 (x:Inputs) : ℝ := v1 x+v60 x
noncomputable def v62 (x:Inputs) : ℝ := v1 x*v61 x
noncomputable def v63 (x:Inputs) : ℝ := v59 x+v62 x
noncomputable def v64 (x:Inputs) : ℝ := v1 x*v63 x
noncomputable def v65 (x:Inputs) : ℝ := v58 x+v64 x
noncomputable def v66 (_:Inputs) : ℝ := ((6:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v67 (_:Inputs) : ℝ := ((2:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v68 (_:Inputs) : ℝ := ((1:ℤ):ℝ)/((2:ℤ):ℝ)
noncomputable def v69 (_:Inputs) : ℝ := ((3:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v70 (x:Inputs) : ℝ := v2 x*v2 x
noncomputable def v71 (x:Inputs) : ℝ := -(v2 x)
noncomputable def v72 (x:Inputs) : ℝ := v61 x+v71 x
noncomputable def v73 (x:Inputs) : ℝ := v70 x*v72 x
noncomputable def v74 (x:Inputs) : ℝ := v2 x+v66 x
noncomputable def v75 (x:Inputs) : ℝ := v65 x*v74 x
noncomputable def v76 (x:Inputs) : ℝ := -(v75 x)
noncomputable def v77 (x:Inputs) : ℝ := v73 x+v76 x
noncomputable def v78 (_:Inputs) : ℝ := ((12:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v79 (x:Inputs) : ℝ := v77 x*v78 x
noncomputable def v80 (x:Inputs) : ℝ := v2 x*v70 x
noncomputable def v81 (x:Inputs) : ℝ := (v79 x)⁻¹
noncomputable def v82 (x:Inputs) : ℝ := v80 x*v81 x
noncomputable def v83 (_:Inputs) : ℝ := ((1:ℤ):ℝ)/((4:ℤ):ℝ)
noncomputable def v84 (x:Inputs) : ℝ := -(v82 x)
noncomputable def v85 (x:Inputs) : ℝ := v83 x+v84 x
noncomputable def v86 (x:Inputs) : ℝ := v2 x*v74 x
noncomputable def v87 (x:Inputs) : ℝ := v65 x*v86 x
noncomputable def v88 (x:Inputs) : ℝ := v81 x*v87 x
noncomputable def v89 (x:Inputs) : ℝ := -(v88 x)
noncomputable def v90 (x:Inputs) : ℝ := (v74 x)⁻¹
noncomputable def v91 (x:Inputs) : ℝ := v70 x*v90 x
noncomputable def v92 (_:Inputs) : ℝ := ((-2:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v93 (x:Inputs) : ℝ := v2 x*v92 x
noncomputable def v94 (_:Inputs) : ℝ := ((8:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v95 (x:Inputs) : ℝ := v2 x*v94 x
noncomputable def v96 (x:Inputs) : ℝ := v66 x+v95 x
noncomputable def v97 (x:Inputs) : ℝ := v85 x*v93 x
noncomputable def v98 (x:Inputs) : ℝ := v89 x*v96 x
noncomputable def v99 (x:Inputs) : ℝ := v97 x+v98 x
noncomputable def v100 (x:Inputs) : ℝ := v85 x*v96 x
noncomputable def v101 (x:Inputs) : ℝ := v31 x*v71 x
noncomputable def v102 (x:Inputs) : ℝ := v2 x*v31 x
noncomputable def v103 (x:Inputs) : ℝ := v99 x+v101 x
noncomputable def v104 (x:Inputs) : ℝ := v100 x+v102 x
noncomputable def v105 (x:Inputs) : ℝ := v2 x*v67 x
noncomputable def v106 (x:Inputs) : ℝ := v69 x+v105 x
noncomputable def v107 (_:Inputs) : ℝ := ((10:ℤ):ℝ)/((1:ℤ):ℝ)
noncomputable def v108 (x:Inputs) : ℝ := v106 x*v107 x
noncomputable def v109 (x:Inputs) : ℝ := (v108 x)⁻¹
noncomputable def v110 (x:Inputs) : ℝ := v103 x*v109 x
noncomputable def v111 (x:Inputs) : ℝ := v104 x*v109 x
noncomputable def v112 (x:Inputs) : ℝ := v3 x+v31 x
noncomputable def v113 (x:Inputs) : ℝ := v3 x*v85 x
noncomputable def v114 (x:Inputs) : ℝ := v89 x+v113 x
noncomputable def v115 (x:Inputs) : ℝ := (v114 x)⁻¹
noncomputable def v116 (x:Inputs) : ℝ := v112 x*v115 x
noncomputable def v117 (x:Inputs) : ℝ := v15 x+v116 x
noncomputable def v118 (x:Inputs) : ℝ := v31 x*v85 x
noncomputable def v119 (x:Inputs) : ℝ := v89 x+v118 x
noncomputable def v120 (x:Inputs) : ℝ := v110 x*v117 x
noncomputable def v121 (x:Inputs) : ℝ := v111 x*v117 x
noncomputable def v122 (x:Inputs) : ℝ := v31 x*v120 x
noncomputable def v123 (x:Inputs) : ℝ := v31 x*v121 x
noncomputable def v124 (x:Inputs) : ℝ := v119 x+v122 x
noncomputable def v125 (x:Inputs) : ℝ := v85 x+v123 x
noncomputable def v126 (x:Inputs) : ℝ := -(v124 x)
noncomputable def v127 (x:Inputs) : ℝ := (v125 x)⁻¹
noncomputable def v128 (x:Inputs) : ℝ := v126 x*v127 x
noncomputable def v129 (x:Inputs) : ℝ := -(v3 x)
noncomputable def v130 (x:Inputs) : ℝ := v128 x+v129 x
noncomputable def v131 (x:Inputs) : ℝ := v85 x+v89 x
noncomputable def v132 (x:Inputs) : ℝ := (v131 x)⁻¹
noncomputable def v133 (x:Inputs) : ℝ := v82 x*v132 x
noncomputable def v134 (x:Inputs) : ℝ := v65 x*v133 x
noncomputable def v135 (x:Inputs) : ℝ := v63 x*v133 x
noncomputable def v136 (x:Inputs) : ℝ := v61 x*v133 x
noncomputable def v137 (x:Inputs) : ℝ := v91 x+v135 x
noncomputable def v138 (x:Inputs) : ℝ := v2 x+v136 x
noncomputable def v139 (x:Inputs) : ℝ := v15 x+v133 x
noncomputable def v140 (x:Inputs) : ℝ := v0 x*v12 x
noncomputable def v141 (x:Inputs) : ℝ := v9 x*v33 x
noncomputable def v142 (x:Inputs) : ℝ := v6 x*v39 x
noncomputable def v143 (x:Inputs) : ℝ := v4 x*v45 x
noncomputable def v144 (x:Inputs) : ℝ := v31 x*v65 x
noncomputable def v145 (x:Inputs) : ℝ := v31 x*v63 x
noncomputable def v146 (x:Inputs) : ℝ := v31 x*v61 x
noncomputable def v147 (x:Inputs) : ℝ := v65 x+v145 x
noncomputable def v148 (x:Inputs) : ℝ := v63 x+v146 x
noncomputable def v149 (x:Inputs) : ℝ := v31 x+v61 x
noncomputable def v150 (x:Inputs) : ℝ := v139 x*v144 x
noncomputable def v151 (x:Inputs) : ℝ := -(v150 x)
noncomputable def v152 (x:Inputs) : ℝ := v139 x*v147 x
noncomputable def v153 (x:Inputs) : ℝ := -(v152 x)
noncomputable def v154 (x:Inputs) : ℝ := v134 x+v153 x
noncomputable def v155 (x:Inputs) : ℝ := v139 x*v148 x
noncomputable def v156 (x:Inputs) : ℝ := -(v155 x)
noncomputable def v157 (x:Inputs) : ℝ := v137 x+v156 x
noncomputable def v158 (x:Inputs) : ℝ := v139 x*v149 x
noncomputable def v159 (x:Inputs) : ℝ := -(v158 x)
noncomputable def v160 (x:Inputs) : ℝ := v138 x+v159 x
noncomputable def v161 (x:Inputs) : ℝ := v144 x*v160 x
noncomputable def v162 (x:Inputs) : ℝ := -(v161 x)
noncomputable def v163 (x:Inputs) : ℝ := v147 x*v160 x
noncomputable def v164 (x:Inputs) : ℝ := -(v163 x)
noncomputable def v165 (x:Inputs) : ℝ := v151 x+v164 x
noncomputable def v166 (x:Inputs) : ℝ := v148 x*v160 x
noncomputable def v167 (x:Inputs) : ℝ := -(v166 x)
noncomputable def v168 (x:Inputs) : ℝ := v154 x+v167 x
noncomputable def v169 (x:Inputs) : ℝ := v149 x*v160 x
noncomputable def v170 (x:Inputs) : ℝ := -(v169 x)
noncomputable def v171 (x:Inputs) : ℝ := v157 x+v170 x
noncomputable def v172 (x:Inputs) : ℝ := v144 x*v171 x
noncomputable def v173 (x:Inputs) : ℝ := -(v172 x)
noncomputable def v174 (x:Inputs) : ℝ := v147 x*v171 x
noncomputable def v175 (x:Inputs) : ℝ := -(v174 x)
noncomputable def v176 (x:Inputs) : ℝ := v162 x+v175 x
noncomputable def v177 (x:Inputs) : ℝ := v148 x*v171 x
noncomputable def v178 (x:Inputs) : ℝ := -(v177 x)
noncomputable def v179 (x:Inputs) : ℝ := v165 x+v178 x
noncomputable def v180 (x:Inputs) : ℝ := v149 x*v171 x
noncomputable def v181 (x:Inputs) : ℝ := -(v180 x)
noncomputable def v182 (x:Inputs) : ℝ := v168 x+v181 x
noncomputable def v183 (x:Inputs) : ℝ := (v138 x)⁻¹
noncomputable def v184 (x:Inputs) : ℝ := v157 x*v183 x
noncomputable def v185 (x:Inputs) : ℝ := v168 x*v183 x
noncomputable def v186 (x:Inputs) : ℝ := v179 x*v183 x
noncomputable def v187 (x:Inputs) : ℝ := v137 x*v184 x
noncomputable def v188 (x:Inputs) : ℝ := -(v187 x)
noncomputable def v189 (x:Inputs) : ℝ := v154 x+v188 x
noncomputable def v190 (x:Inputs) : ℝ := v137 x*v185 x
noncomputable def v191 (x:Inputs) : ℝ := -(v190 x)
noncomputable def v192 (x:Inputs) : ℝ := v165 x+v191 x
noncomputable def v193 (x:Inputs) : ℝ := v137 x*v186 x
noncomputable def v194 (x:Inputs) : ℝ := -(v193 x)
noncomputable def v195 (x:Inputs) : ℝ := v176 x+v194 x
noncomputable def v196 (x:Inputs) : ℝ := v134 x*v184 x
noncomputable def v197 (x:Inputs) : ℝ := -(v196 x)
noncomputable def v198 (x:Inputs) : ℝ := v151 x+v197 x
noncomputable def v199 (x:Inputs) : ℝ := v134 x*v185 x
noncomputable def v200 (x:Inputs) : ℝ := -(v199 x)
noncomputable def v201 (x:Inputs) : ℝ := v162 x+v200 x
noncomputable def v202 (x:Inputs) : ℝ := v134 x*v186 x
noncomputable def v203 (x:Inputs) : ℝ := -(v202 x)
noncomputable def v204 (x:Inputs) : ℝ := v173 x+v203 x
noncomputable def v205 (x:Inputs) : ℝ := v139 x*v184 x
noncomputable def v206 (x:Inputs) : ℝ := -(v205 x)
noncomputable def v207 (x:Inputs) : ℝ := v160 x+v206 x
noncomputable def v208 (x:Inputs) : ℝ := v139 x*v185 x
noncomputable def v209 (x:Inputs) : ℝ := -(v208 x)
noncomputable def v210 (x:Inputs) : ℝ := v171 x+v209 x
noncomputable def v211 (x:Inputs) : ℝ := v139 x*v186 x
noncomputable def v212 (x:Inputs) : ℝ := -(v211 x)
noncomputable def v213 (x:Inputs) : ℝ := v182 x+v212 x
noncomputable def v214 (x:Inputs) : ℝ := (v189 x)⁻¹
noncomputable def v215 (x:Inputs) : ℝ := v192 x*v214 x
noncomputable def v216 (x:Inputs) : ℝ := v195 x*v214 x
noncomputable def v217 (x:Inputs) : ℝ := v184 x*v215 x
noncomputable def v218 (x:Inputs) : ℝ := -(v217 x)
noncomputable def v219 (x:Inputs) : ℝ := v185 x+v218 x
noncomputable def v220 (x:Inputs) : ℝ := v184 x*v216 x
noncomputable def v221 (x:Inputs) : ℝ := -(v220 x)
noncomputable def v222 (x:Inputs) : ℝ := v186 x+v221 x
noncomputable def v223 (x:Inputs) : ℝ := v198 x*v215 x
noncomputable def v224 (x:Inputs) : ℝ := -(v223 x)
noncomputable def v225 (x:Inputs) : ℝ := v201 x+v224 x
noncomputable def v226 (x:Inputs) : ℝ := v198 x*v216 x
noncomputable def v227 (x:Inputs) : ℝ := -(v226 x)
noncomputable def v228 (x:Inputs) : ℝ := v204 x+v227 x
noncomputable def v229 (x:Inputs) : ℝ := v207 x*v215 x
noncomputable def v230 (x:Inputs) : ℝ := -(v229 x)
noncomputable def v231 (x:Inputs) : ℝ := v210 x+v230 x
noncomputable def v232 (x:Inputs) : ℝ := v207 x*v216 x
noncomputable def v233 (x:Inputs) : ℝ := -(v232 x)
noncomputable def v234 (x:Inputs) : ℝ := v213 x+v233 x
noncomputable def v235 (x:Inputs) : ℝ := (v225 x)⁻¹
noncomputable def v236 (x:Inputs) : ℝ := v228 x*v235 x
noncomputable def v237 (x:Inputs) : ℝ := v219 x*v236 x
noncomputable def v238 (x:Inputs) : ℝ := -(v237 x)
noncomputable def v239 (x:Inputs) : ℝ := v222 x+v238 x
noncomputable def v240 (x:Inputs) : ℝ := v219 x*v235 x
noncomputable def v241 (x:Inputs) : ℝ := -(v240 x)
noncomputable def v242 (x:Inputs) : ℝ := v215 x*v236 x
noncomputable def v243 (x:Inputs) : ℝ := -(v242 x)
noncomputable def v244 (x:Inputs) : ℝ := v216 x+v243 x
noncomputable def v245 (x:Inputs) : ℝ := v215 x*v235 x
noncomputable def v246 (x:Inputs) : ℝ := -(v245 x)
noncomputable def v247 (x:Inputs) : ℝ := v231 x*v236 x
noncomputable def v248 (x:Inputs) : ℝ := -(v247 x)
noncomputable def v249 (x:Inputs) : ℝ := v234 x+v248 x
noncomputable def v250 (x:Inputs) : ℝ := v231 x*v235 x
noncomputable def v251 (x:Inputs) : ℝ := -(v250 x)
noncomputable def v252 (x:Inputs) : ℝ := (v249 x)⁻¹
noncomputable def v253 (x:Inputs) : ℝ := v251 x*v252 x
noncomputable def v254 (x:Inputs) : ℝ := v239 x*v253 x
noncomputable def v255 (x:Inputs) : ℝ := -(v254 x)
noncomputable def v256 (x:Inputs) : ℝ := v241 x+v255 x
noncomputable def v257 (x:Inputs) : ℝ := v244 x*v253 x
noncomputable def v258 (x:Inputs) : ℝ := -(v257 x)
noncomputable def v259 (x:Inputs) : ℝ := v246 x+v258 x
noncomputable def v260 (x:Inputs) : ℝ := v236 x*v253 x
noncomputable def v261 (x:Inputs) : ℝ := -(v260 x)
noncomputable def v262 (x:Inputs) : ℝ := v235 x+v261 x
noncomputable def v263 (x:Inputs) : ℝ := v140 x*v256 x
noncomputable def v264 (x:Inputs) : ℝ := v259 x+v263 x
noncomputable def v265 (x:Inputs) : ℝ := v140 x*v259 x
noncomputable def v266 (x:Inputs) : ℝ := v262 x+v265 x
noncomputable def v267 (x:Inputs) : ℝ := v140 x*v262 x
noncomputable def v268 (x:Inputs) : ℝ := v253 x+v267 x
noncomputable def v269 (x:Inputs) : ℝ := v140 x*v253 x
noncomputable def v270 (x:Inputs) : ℝ := v141 x*v256 x
noncomputable def v271 (x:Inputs) : ℝ := v266 x+v270 x
noncomputable def v272 (x:Inputs) : ℝ := v141 x*v259 x
noncomputable def v273 (x:Inputs) : ℝ := v268 x+v272 x
noncomputable def v274 (x:Inputs) : ℝ := v141 x*v262 x
noncomputable def v275 (x:Inputs) : ℝ := v269 x+v274 x
noncomputable def v276 (x:Inputs) : ℝ := v141 x*v253 x
noncomputable def v277 (x:Inputs) : ℝ := v142 x*v256 x
noncomputable def v278 (x:Inputs) : ℝ := v273 x+v277 x
noncomputable def v279 (x:Inputs) : ℝ := v142 x*v259 x
noncomputable def v280 (x:Inputs) : ℝ := v275 x+v279 x
noncomputable def v281 (x:Inputs) : ℝ := v142 x*v262 x
noncomputable def v282 (x:Inputs) : ℝ := v276 x+v281 x
noncomputable def v283 (x:Inputs) : ℝ := v142 x*v253 x
noncomputable def v284 (x:Inputs) : ℝ := v143 x*v256 x
noncomputable def v285 (x:Inputs) : ℝ := v280 x+v284 x
noncomputable def v286 (x:Inputs) : ℝ := v143 x*v259 x
noncomputable def v287 (x:Inputs) : ℝ := v282 x+v286 x
noncomputable def v288 (x:Inputs) : ℝ := v143 x*v262 x
noncomputable def v289 (x:Inputs) : ℝ := v283 x+v288 x
noncomputable def v290 (x:Inputs) : ℝ := v143 x*v253 x
noncomputable def v291 (x:Inputs) : ℝ := v144 x*v290 x
noncomputable def v292 (x:Inputs) : ℝ := -(v291 x)
noncomputable def v293 (x:Inputs) : ℝ := v278 x+v292 x
noncomputable def v294 (x:Inputs) : ℝ := v147 x*v290 x
noncomputable def v295 (x:Inputs) : ℝ := -(v294 x)
noncomputable def v296 (x:Inputs) : ℝ := v285 x+v295 x
noncomputable def v297 (x:Inputs) : ℝ := v148 x*v290 x
noncomputable def v298 (x:Inputs) : ℝ := -(v297 x)
noncomputable def v299 (x:Inputs) : ℝ := v287 x+v298 x
noncomputable def v300 (x:Inputs) : ℝ := v149 x*v290 x
noncomputable def v301 (x:Inputs) : ℝ := -(v300 x)
noncomputable def v302 (x:Inputs) : ℝ := v289 x+v301 x
noncomputable def v303 (x:Inputs) : ℝ := v144 x*v302 x
noncomputable def v304 (x:Inputs) : ℝ := -(v303 x)
noncomputable def v305 (x:Inputs) : ℝ := v271 x+v304 x
noncomputable def v306 (x:Inputs) : ℝ := v147 x*v302 x
noncomputable def v307 (x:Inputs) : ℝ := -(v306 x)
noncomputable def v308 (x:Inputs) : ℝ := v293 x+v307 x
noncomputable def v309 (x:Inputs) : ℝ := v148 x*v302 x
noncomputable def v310 (x:Inputs) : ℝ := -(v309 x)
noncomputable def v311 (x:Inputs) : ℝ := v296 x+v310 x
noncomputable def v312 (x:Inputs) : ℝ := v149 x*v302 x
noncomputable def v313 (x:Inputs) : ℝ := -(v312 x)
noncomputable def v314 (x:Inputs) : ℝ := v299 x+v313 x
noncomputable def v315 (x:Inputs) : ℝ := v144 x*v314 x
noncomputable def v316 (x:Inputs) : ℝ := -(v315 x)
noncomputable def v317 (x:Inputs) : ℝ := v264 x+v316 x
noncomputable def v318 (x:Inputs) : ℝ := v147 x*v314 x
noncomputable def v319 (x:Inputs) : ℝ := -(v318 x)
noncomputable def v320 (x:Inputs) : ℝ := v305 x+v319 x
noncomputable def v321 (x:Inputs) : ℝ := v148 x*v314 x
noncomputable def v322 (x:Inputs) : ℝ := -(v321 x)
noncomputable def v323 (x:Inputs) : ℝ := v308 x+v322 x
noncomputable def v324 (x:Inputs) : ℝ := v149 x*v314 x
noncomputable def v325 (x:Inputs) : ℝ := -(v324 x)
noncomputable def v326 (x:Inputs) : ℝ := v311 x+v325 x
noncomputable def v327 (x:Inputs) : ℝ := v144 x*v326 x
noncomputable def v328 (x:Inputs) : ℝ := -(v327 x)
noncomputable def v329 (x:Inputs) : ℝ := v256 x+v328 x
noncomputable def v330 (x:Inputs) : ℝ := v147 x*v326 x
noncomputable def v331 (x:Inputs) : ℝ := -(v330 x)
noncomputable def v332 (x:Inputs) : ℝ := v317 x+v331 x
noncomputable def v333 (x:Inputs) : ℝ := v148 x*v326 x
noncomputable def v334 (x:Inputs) : ℝ := -(v333 x)
noncomputable def v335 (x:Inputs) : ℝ := v320 x+v334 x
noncomputable def v336 (x:Inputs) : ℝ := v149 x*v326 x
noncomputable def v337 (x:Inputs) : ℝ := -(v336 x)
noncomputable def v338 (x:Inputs) : ℝ := v323 x+v337 x
noncomputable def v339 (x:Inputs) : ℝ := v144 x*v338 x
noncomputable def v340 (x:Inputs) : ℝ := -(v339 x)
noncomputable def v341 (x:Inputs) : ℝ := v147 x*v338 x
noncomputable def v342 (x:Inputs) : ℝ := -(v341 x)
noncomputable def v343 (x:Inputs) : ℝ := v329 x+v342 x
noncomputable def v344 (x:Inputs) : ℝ := v148 x*v338 x
noncomputable def v345 (x:Inputs) : ℝ := -(v344 x)
noncomputable def v346 (x:Inputs) : ℝ := v332 x+v345 x
noncomputable def v347 (x:Inputs) : ℝ := v149 x*v338 x
noncomputable def v348 (x:Inputs) : ℝ := -(v347 x)
noncomputable def v349 (x:Inputs) : ℝ := v335 x+v348 x
noncomputable def v350 (x:Inputs) : ℝ := v65 x*v68 x
noncomputable def v351 (_:Inputs) : ℝ := ((1:ℤ):ℝ)/((3:ℤ):ℝ)
noncomputable def v352 (x:Inputs) : ℝ := v63 x*v351 x
noncomputable def v353 (x:Inputs) : ℝ := v61 x*v83 x
noncomputable def v354 (_:Inputs) : ℝ := ((1:ℤ):ℝ)/((5:ℤ):ℝ)
noncomputable def v355 (x:Inputs) : ℝ := v65 x*v351 x
noncomputable def v356 (x:Inputs) : ℝ := v63 x*v83 x
noncomputable def v357 (x:Inputs) : ℝ := v61 x*v354 x
noncomputable def v358 (x:Inputs) : ℝ := v31 x*v355 x
noncomputable def v359 (x:Inputs) : ℝ := v31 x*v356 x
noncomputable def v360 (x:Inputs) : ℝ := v31 x*v357 x
noncomputable def v361 (_:Inputs) : ℝ := ((-1:ℤ):ℝ)/((6:ℤ):ℝ)
noncomputable def v362 (x:Inputs) : ℝ := v352 x+v358 x
noncomputable def v363 (x:Inputs) : ℝ := v353 x+v359 x
noncomputable def v364 (x:Inputs) : ℝ := v354 x+v360 x
noncomputable def v365 (x:Inputs) : ℝ := v256 x*v350 x
noncomputable def v366 (x:Inputs) : ℝ := v259 x*v350 x
noncomputable def v367 (x:Inputs) : ℝ := v262 x*v350 x
noncomputable def v368 (x:Inputs) : ℝ := v253 x*v350 x
noncomputable def v369 (x:Inputs) : ℝ := v256 x*v362 x
noncomputable def v370 (x:Inputs) : ℝ := v366 x+v369 x
noncomputable def v371 (x:Inputs) : ℝ := v259 x*v362 x
noncomputable def v372 (x:Inputs) : ℝ := v367 x+v371 x
noncomputable def v373 (x:Inputs) : ℝ := v262 x*v362 x
noncomputable def v374 (x:Inputs) : ℝ := v368 x+v373 x
noncomputable def v375 (x:Inputs) : ℝ := v253 x*v362 x
noncomputable def v376 (x:Inputs) : ℝ := v256 x*v363 x
noncomputable def v377 (x:Inputs) : ℝ := v372 x+v376 x
noncomputable def v378 (x:Inputs) : ℝ := v259 x*v363 x
noncomputable def v379 (x:Inputs) : ℝ := v374 x+v378 x
noncomputable def v380 (x:Inputs) : ℝ := v262 x*v363 x
noncomputable def v381 (x:Inputs) : ℝ := v375 x+v380 x
noncomputable def v382 (x:Inputs) : ℝ := v253 x*v363 x
noncomputable def v383 (x:Inputs) : ℝ := v256 x*v364 x
noncomputable def v384 (x:Inputs) : ℝ := v379 x+v383 x
noncomputable def v385 (x:Inputs) : ℝ := v259 x*v364 x
noncomputable def v386 (x:Inputs) : ℝ := v381 x+v385 x
noncomputable def v387 (x:Inputs) : ℝ := v262 x*v364 x
noncomputable def v388 (x:Inputs) : ℝ := v382 x+v387 x
noncomputable def v389 (x:Inputs) : ℝ := v253 x*v364 x
noncomputable def v390 (x:Inputs) : ℝ := v256 x*v361 x
noncomputable def v391 (x:Inputs) : ℝ := v386 x+v390 x
noncomputable def v392 (x:Inputs) : ℝ := v259 x*v361 x
noncomputable def v393 (x:Inputs) : ℝ := v388 x+v392 x
noncomputable def v394 (x:Inputs) : ℝ := v262 x*v361 x
noncomputable def v395 (x:Inputs) : ℝ := v389 x+v394 x
noncomputable def v396 (x:Inputs) : ℝ := v253 x*v361 x
noncomputable def v397 (x:Inputs) : ℝ := v144 x*v396 x
noncomputable def v398 (x:Inputs) : ℝ := -(v397 x)
noncomputable def v399 (x:Inputs) : ℝ := v384 x+v398 x
noncomputable def v400 (x:Inputs) : ℝ := v147 x*v396 x
noncomputable def v401 (x:Inputs) : ℝ := -(v400 x)
noncomputable def v402 (x:Inputs) : ℝ := v391 x+v401 x
noncomputable def v403 (x:Inputs) : ℝ := v148 x*v396 x
noncomputable def v404 (x:Inputs) : ℝ := -(v403 x)
noncomputable def v405 (x:Inputs) : ℝ := v393 x+v404 x
noncomputable def v406 (x:Inputs) : ℝ := v149 x*v396 x
noncomputable def v407 (x:Inputs) : ℝ := -(v406 x)
noncomputable def v408 (x:Inputs) : ℝ := v395 x+v407 x
noncomputable def v409 (x:Inputs) : ℝ := v144 x*v408 x
noncomputable def v410 (x:Inputs) : ℝ := -(v409 x)
noncomputable def v411 (x:Inputs) : ℝ := v377 x+v410 x
noncomputable def v412 (x:Inputs) : ℝ := v147 x*v408 x
noncomputable def v413 (x:Inputs) : ℝ := -(v412 x)
noncomputable def v414 (x:Inputs) : ℝ := v399 x+v413 x
noncomputable def v415 (x:Inputs) : ℝ := v148 x*v408 x
noncomputable def v416 (x:Inputs) : ℝ := -(v415 x)
noncomputable def v417 (x:Inputs) : ℝ := v402 x+v416 x
noncomputable def v418 (x:Inputs) : ℝ := v149 x*v408 x
noncomputable def v419 (x:Inputs) : ℝ := -(v418 x)
noncomputable def v420 (x:Inputs) : ℝ := v405 x+v419 x
noncomputable def v421 (x:Inputs) : ℝ := v144 x*v420 x
noncomputable def v422 (x:Inputs) : ℝ := -(v421 x)
noncomputable def v423 (x:Inputs) : ℝ := v370 x+v422 x
noncomputable def v424 (x:Inputs) : ℝ := v147 x*v420 x
noncomputable def v425 (x:Inputs) : ℝ := -(v424 x)
noncomputable def v426 (x:Inputs) : ℝ := v411 x+v425 x
noncomputable def v427 (x:Inputs) : ℝ := v148 x*v420 x
noncomputable def v428 (x:Inputs) : ℝ := -(v427 x)
noncomputable def v429 (x:Inputs) : ℝ := v414 x+v428 x
noncomputable def v430 (x:Inputs) : ℝ := v149 x*v420 x
noncomputable def v431 (x:Inputs) : ℝ := -(v430 x)
noncomputable def v432 (x:Inputs) : ℝ := v417 x+v431 x
noncomputable def v433 (x:Inputs) : ℝ := v144 x*v432 x
noncomputable def v434 (x:Inputs) : ℝ := -(v433 x)
noncomputable def v435 (x:Inputs) : ℝ := v365 x+v434 x
noncomputable def v436 (x:Inputs) : ℝ := v147 x*v432 x
noncomputable def v437 (x:Inputs) : ℝ := -(v436 x)
noncomputable def v438 (x:Inputs) : ℝ := v423 x+v437 x
noncomputable def v439 (x:Inputs) : ℝ := v148 x*v432 x
noncomputable def v440 (x:Inputs) : ℝ := -(v439 x)
noncomputable def v441 (x:Inputs) : ℝ := v426 x+v440 x
noncomputable def v442 (x:Inputs) : ℝ := v149 x*v432 x
noncomputable def v443 (x:Inputs) : ℝ := -(v442 x)
noncomputable def v444 (x:Inputs) : ℝ := v429 x+v443 x
noncomputable def v445 (x:Inputs) : ℝ := v144 x*v444 x
noncomputable def v446 (x:Inputs) : ℝ := -(v445 x)
noncomputable def v447 (x:Inputs) : ℝ := v147 x*v444 x
noncomputable def v448 (x:Inputs) : ℝ := -(v447 x)
noncomputable def v449 (x:Inputs) : ℝ := v435 x+v448 x
noncomputable def v450 (x:Inputs) : ℝ := v148 x*v444 x
noncomputable def v451 (x:Inputs) : ℝ := -(v450 x)
noncomputable def v452 (x:Inputs) : ℝ := v438 x+v451 x
noncomputable def v453 (x:Inputs) : ℝ := v149 x*v444 x
noncomputable def v454 (x:Inputs) : ℝ := -(v453 x)
noncomputable def v455 (x:Inputs) : ℝ := v441 x+v454 x
noncomputable def v456 (x:Inputs) : ℝ := v144 x*v455 x
noncomputable def v457 (x:Inputs) : ℝ := -(v456 x)
noncomputable def v458 (x:Inputs) : ℝ := v147 x*v455 x
noncomputable def v459 (x:Inputs) : ℝ := -(v458 x)
noncomputable def v460 (x:Inputs) : ℝ := v446 x+v459 x
noncomputable def v461 (x:Inputs) : ℝ := v148 x*v455 x
noncomputable def v462 (x:Inputs) : ℝ := -(v461 x)
noncomputable def v463 (x:Inputs) : ℝ := v449 x+v462 x
noncomputable def v464 (x:Inputs) : ℝ := v149 x*v455 x
noncomputable def v465 (x:Inputs) : ℝ := -(v464 x)
noncomputable def v466 (x:Inputs) : ℝ := v452 x+v465 x
noncomputable def v467 (x:Inputs) : ℝ := v3 x*v466 x
noncomputable def v468 (x:Inputs) : ℝ := v463 x+v467 x
noncomputable def v469 (x:Inputs) : ℝ := v3 x*v468 x
noncomputable def v470 (x:Inputs) : ℝ := v460 x+v469 x
noncomputable def v471 (x:Inputs) : ℝ := v3 x*v470 x
noncomputable def v472 (x:Inputs) : ℝ := v457 x+v471 x
noncomputable def v473 (x:Inputs) : ℝ := v3 x*v349 x
noncomputable def v474 (x:Inputs) : ℝ := v346 x+v473 x
noncomputable def v475 (x:Inputs) : ℝ := v3 x*v474 x
noncomputable def v476 (x:Inputs) : ℝ := v343 x+v475 x
noncomputable def v477 (x:Inputs) : ℝ := v3 x*v476 x
noncomputable def v478 (x:Inputs) : ℝ := v340 x+v477 x
noncomputable def v479 (x:Inputs) : ℝ := (v478 x)⁻¹
noncomputable def v480 (x:Inputs) : ℝ := v472 x*v479 x
noncomputable def v481 (x:Inputs) : ℝ := v340 x*v480 x
noncomputable def v482 (x:Inputs) : ℝ := v343 x*v480 x
noncomputable def v483 (x:Inputs) : ℝ := v346 x*v480 x
noncomputable def v484 (x:Inputs) : ℝ := v349 x*v480 x
noncomputable def v485 (x:Inputs) : ℝ := v31 x*v481 x
noncomputable def v486 (x:Inputs) : ℝ := v31 x*v482 x
noncomputable def v487 (x:Inputs) : ℝ := v31 x*v483 x
noncomputable def v488 (x:Inputs) : ℝ := v31 x*v484 x
noncomputable def v489 (x:Inputs) : ℝ := v457 x+v485 x
noncomputable def v490 (x:Inputs) : ℝ := v460 x+v486 x
noncomputable def v491 (x:Inputs) : ℝ := v463 x+v487 x
noncomputable def v492 (x:Inputs) : ℝ := v466 x+v488 x
noncomputable def v493 (x:Inputs) : ℝ := v130 x*v492 x
noncomputable def v494 (x:Inputs) : ℝ := v491 x+v493 x
noncomputable def v495 (x:Inputs) : ℝ := v130 x*v494 x
noncomputable def v496 (x:Inputs) : ℝ := v490 x+v495 x
noncomputable def v497 (x:Inputs) : ℝ := v130 x*v496 x
noncomputable def v498 (x:Inputs) : ℝ := v489 x+v497 x
namespace End0
def b0 : Box := ⟨45040224444887847363393660467584000000000000000000000000000000000000000000000000000000,45040224444887847363393660467584000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640317150835401737882027387123679417560343479909506870845095,47744274615695296768863744640317150835401737882027387123679417560343479910308700258123⟩
def b2 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b3 : Box := ⟨79378956339712062309928991082195202315632857033480239049650965074907524462953811716491,79378956339712062309928991082195202315632857033480239049659781282538691619263577240521⟩
def b4 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638528000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361472000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000,-2931357689791312603291434563173129057678614360043196569523785236480000000000000000000000⟩
def b9 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b10 : Box := ⟨2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000,2668642310208687396708565436826870942321385639956803430476214763520000000000000000000000⟩
def b11 : Box := ⟨1201962486149232998653474041964534029721838496308534955407894374775730229068961425373576,1201962486149232998653474041964534029721838496308534955407894374775730229068961425373577⟩
def b12 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b13 : Box := ⟨-198037513850767001346525958035465970278161503691465044592105625224269770931038574626424,-198037513850767001346525958035465970278161503691465044592105625224269770931038574626423⟩
def b14 : Box := ⟨-89196540723461315467218183675641089486525753263860572990645091001908873802353981578987,-89196540723461315467218183675641089486525753263860572990645091001908873802353981578985⟩
def b15 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b16 : Box := ⟨10803459276538684532781816324358910513474246736139427009354908998091126197646018421013,10803459276538684532781816324358910513474246736139427009354908998091126197646018421015⟩
def b17 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b18 : Box := ⟨5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721088000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278912000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000,-12185493266992437536328490217976092466989930845850046361360467886080000000000000000000000⟩
def b22 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b23 : Box := ⟨17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000,17814506733007562463671509782023907533010069154149953638639532113920000000000000000000000⟩
def b24 : Box := ⟨8023693816296263593461737733134209184049314982751847326247901978049437862788164479745527,8023693816296263593461737733134209184049314982751847326247901978049437862788164479745528⟩
def b25 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b26 : Box := ⟨-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254473,-3976306183703736406538262266865790815950685017248152673752098021950562137211835520254472⟩
def b27 : Box := ⟨-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263863,-1790937229756117359131446320666974983629376793020174527035616639419289677630051896263861⟩
def b28 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b29 : Box := ⟨209062770243882640868553679333025016370623206979825472964383360580710322369948103736137,209062770243882640868553679333025016370623206979825472964383360580710322369948103736139⟩
def b30 : Box := ⟨94162340948544945920599106362866855747393529794121385524455506052869903642445915055952,94162340948544945920599106362866855747393529794121385524455506052869903642445915055954⟩
def b31 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b32 : Box := ⟨-5837659051455054079400893637133144252606470205878614475544493947130096357554084944048,-5837659051455054079400893637133144252606470205878614475544493947130096357554084944046⟩
def b33 : Box := ⟨20286218180458727981753164669141117674318705713257224535147970560000000000000000000000,20286218180458727981753164669141117674318705713257224535147970560000000000000000000000⟩
def b34 : Box := ⟨-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521800,-1296415113184642143933817958923069261616909608336731241122589079770935143717522210521560⟩
def b35 : Box := ⟨-326908906881483028446450043679456078145962331529202410630491661039285396023028756866688,-326908906881483028446450043679456078145962331529202410630491661039285396023028756866576⟩
def b36 : Box := ⟨326908906881483028446450043679456078145962331529202410630491661039285396023028756866576,326908906881483028446450043679456078145962331529202410630491661039285396023028756866688⟩
def b37 : Box := ⟨-969506206303159115487367915243613183470947276807528830492097418731649747694493453655224,-969506206303159115487367915243613183470947276807528830492097418731649747694493453654872⟩
def b38 : Box := ⟨-196676144283747166653471780386335300161213172971752988560178844235797886958223141115556,-196676144283747166653471780386335300161213172971752988560178844235797886958223141115484⟩
def b39 : Box := ⟨9136958199858254685016544952087712246776423243384328960960092900374529263546700604132,9136958199858254685016544952087712246776423243384328960960092900374529263546700604133⟩
def b40 : Box := ⟨3241037782961605359834544897307673154042274020841828102806472699427337859293805526303900,3241037782961605359834544897307673154042274020841828102806472699427337859293805526304500⟩
def b41 : Box := ⟨490363360322224542669675065519184117218943497293803615945737491558928094034543135299864,490363360322224542669675065519184117218943497293803615945737491558928094034543135300032⟩
def b42 : Box := ⟨-490363360322224542669675065519184117218943497293803615945737491558928094034543135300032,-490363360322224542669675065519184117218943497293803615945737491558928094034543135299864⟩
def b43 : Box := ⟨2750674422639380817164869831788489036823330523548024486860735207868409765259262391003868,2750674422639380817164869831788489036823330523548024486860735207868409765259262391004636⟩
def b44 : Box := ⟨251327972210752609878633057726899277920620298302398650714917709427954553804765074904416,251327972210752609878633057726899277920620298302398650714917709427954553804765074904515⟩
def b45 : Box := ⟨4115306480651742242464419461285717844782054267571868708612294315941704388942115932575,4115306480651742242464419461285717844782054267571868708612294315941704388942115932576⟩
def b46 : Box := ⟨-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934950,-3565141561257765895817999387038440469446501422926010913087119969370071645223186078934290⟩
def b47 : Box := ⟨-245181680161112271334837532759592058609471748646901807972868745779464047017271567650016,-245181680161112271334837532759592058609471748646901807972868745779464047017271567649932⟩
def b48 : Box := ⟨245181680161112271334837532759592058609471748646901807972868745779464047017271567649932,245181680161112271334837532759592058609471748646901807972868745779464047017271567650016⟩
def b49 : Box := ⟨-3319959881096653624483161854278848410837029674279109105114251223590607598205914511285018,-3319959881096653624483161854278848410837029674279109105114251223590607598205914511284274⟩
def b50 : Box := ⟨-136626524141808462649488830611897463373878918532912595637035520191341101585428707504416,-136626524141808462649488830611897463373878918532912595637035520191341101585428707504351⟩
def b51 : Box := ⟨1853543275480559780086368135652228722809008717184896328001827480312678582797984784590,1853543275480559780086368135652228722809008717184896328001827480312678582797984784592⟩
def b52 : Box := ⟨1426056624503106358327199754815376187778600569170404365234847987748028658089274431573716,1426056624503106358327199754815376187778600569170404365234847987748028658089274431573980⟩
def b53 : Box := ⟨26432576668022384649490426079868533703706425434530646538820296890792919213159675483296,26432576668022384649490426079868533703706425434530646538820296890792919213159675483331⟩
def b54 : Box := ⟨-110193947473786077999998404532028929670172493098381949098215223300548182372269032021120,-110193947473786077999998404532028929670172493098381949098215223300548182372269032021020⟩
def b55 : Box := ⟨141134024736966531878634653194870348250447805204016701616702486127406371432496042883296,141134024736966531878634653194870348250447805204016701616702486127406371432496042883495⟩
def b56 : Box := ⟨-55542119546780634774837127191464951910765367767736286943476358108391515525727098232260,-55542119546780634774837127191464951910765367767736286943476358108391515525727098231989⟩
def b57 : Box := ⟨378321043975171925756343887934382873767737713665667063810536492783055092791658175564263,378321043975171925756343887934382873767737713665667063810536492783055092791658175564765⟩
def b58 : Box := ⟨-210127526515318527192415939224268931087961274535946043907244009365440091960938414458273,-210127526515318527192415939224268931087961274535946043907244009365440091960938414456968⟩
def b59 : Box := ⟨533939715789069176889089399546732884577614731945563204767102811934948475974508628843623,533939715789069176889089399546732884577614731945563204767102811934948475974508628845085⟩
def b60 : Box := ⟨-416886892480280081525441257815122358767920354009547980967753884626807765446099113718968,-416886892480280081525441257815122358767920354009547980967753884626807765446099113718036⟩
def b61 : Box := ⟨-369142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-369142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b62 : Box := ⟨-176244465196834045158198525367480816016114497637272338676624136933268722823892092954029,-176244465196834045158198525367480816016114497637272338676624136933268722820549371230618⟩
def b63 : Box := ⟨357695250592235131730890874179252068561500234308290866090478675001679753150616535889594,357695250592235131730890874179252068561500234308290866090478675001679753153959257614467⟩
def b64 : Box := ⟨170779002730056198679850427039661094354814160830562196450696096165078141364102959379719,170779002730056198679850427039661094354814160830562196450696096165078141368567023347935⟩
def b65 : Box := ⟨-39348523785262328512565512184607836733147113705383847456547913200361950596835455078554,-39348523785262328512565512184607836733147113705383847456547913200361950592371391109033⟩
def b66 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b67 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b68 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b69 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b70 : Box := ⟨354831863300396277026143217243178307031118660049917948158626331264540116395198764657461,354831863300396277026143217243178307031118660049917948158626331264856871190283331221049⟩
def b71 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b72 : Box := ⟨-180772805182086138856750634149145423459622270293600995981750302558578081824305615738637,-180772805182086138856750634149145423459622270293600995981750302558494003915644297300421⟩
def b73 : Box := ⟨-641439512967991565412884835649796444421641285729586262723376202764457033730074737253698,-641439512967991565412884835649796444421641285729586262723376202763586091991524636096489⟩
def b74 : Box := ⟨411630187317501354100173120974340215527103654166080402137675835492029718379853883840508,411630187317501354100173120974340215527103654166080402137675835492113796287713372864764⟩
def b75 : Box := ⟨-161970402163946897133464326115360450996218098623591590048174301436592527948365750783974,-161970402163946897133464326115360450996218098623591590048174301436559444514418073920847⟩
def b76 : Box := ⟨161970402163946897133464326115360450996218098623591590048174301436559444514418073920847,161970402163946897133464326115360450996218098623591590048174301436592527948365750783974⟩
def b77 : Box := ⟨-479469110804044668279420509534435993425423187105994672675201901327897589215656663332851,-479469110804044668279420509534435993425423187105994672675201901326993564043158885312515⟩
def b78 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b79 : Box := ⟨-5753629329648536019353046114413231921105078245271936072102422815934771070587879959994212,-5753629329648536019353046114413231921105078245271936072102422815923922768517906623750180⟩
def b80 : Box := ⟨-668396116236776124535474520830151618783981698874688114016673509814396145253220529105314,-668396116236776124535474520830151618783981698874688114016673509813501139631975083409133⟩
def b81 : Box := ⟨-1738033409359524406580236750550037674906156392226919441311096373657313065187518593555,-1738033409359524406580236750550037674906156392226919441311096373654036053348177616210⟩
def b82 : Box := ⟨11616947807056689759467612049651606856808274160621580664248746317568807664193531930429,11616947807056689759467612049651606856808274160621580664248746317606266580769197976373⟩
def b83 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b84 : Box := ⟨-11616947807056689759467612049651606856808274160621580664248746317606266580769197976373,-11616947807056689759467612049651606856808274160621580664248746317568807664193531930429⟩
def b85 : Box := ⟨13383052192943310240532387950348393143191725839378419335751253682393733419230802023627,13383052192943310240532387950348393143191725839378419335751253682431192335806468069571⟩
def b86 : Box := ⟨-775387012794595598372818056910780399806259414953599639015318655783123195928135649017698,-775387012794595598372818056910780399806259414953599639015318655782618728480978714872161⟩
def b87 : Box := ⟨305103343157316503437581606383162335758189097509499324436821432044094987770159934709765,305103343157316503437581606383162335758189097509499324436821432044293488298207158872759⟩
def b88 : Box := ⟨-5302798037146997241558607309257716798819719534480754663632836996977661946873807819517,-5302798037146997241558607309257716798819719534480754663632836996964213668701101598929⟩
def b89 : Box := ⟨5302798037146997241558607309257716798819719534480754663632836996964213668701101598929,5302798037146997241558607309257716798819719534480754663632836996977661946873807819517⟩
def b90 : Box := ⟨24293650728503866985983136908225996641177603374991168711224423296484300928255572991747,24293650728503866985983136908225996641177603374991168711224423296489263050545079120685⟩
def b91 : Box := ⟨86201613543640565595566049670476094609497375665762475741755074165548629704914000567678,86201613543640565595566049670476094609497375665762475741755074165643188199476732185137⟩
def b92 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b93 : Box := ⟨376739625364997291799653758051319568945792691667839195724648329015772407424573254270472,376739625364997291799653758051319568945792691667839195724648329015940563240292232318984⟩
def b94 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b95 : Box := ⟨-1506958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-1506958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b96 : Box := ⟨-906958501459989167198615032205278275783170766671356782898593316063762252961168929275936,-906958501459989167198615032205278275783170766671356782898593316063089629698293017081888⟩
def b97 : Box := ⟨50419260694096681527145571714197238362793323308373306001837171271991559797385938595197,50419260694096681527145571714197238362793323308373306001837171272155186759942030132290⟩
def b98 : Box := ⟨-48094177613158125877848271094739010921336123768804166878592838868407479517007501706614,-48094177613158125877848271094739010921336123768804166878592838868249841361638976595251⟩
def b99 : Box := ⟨2325083080938555649297300619458227441457199539569139123244332403584080280378436888583,2325083080938555649297300619458227441457199539569139123244332403905345398303053537039⟩
def b100 : Box := ⟨-121378729618726864665387959154698594592022938197222707992841162994033593024929312111731,-121378729618726864665387959154698594592022938197222707992841162993603838674158942239028⟩
def b101 : Box := ⟨-188369812682498645899826879025659784472896345833919597862324164507970281620146116159492,-188369812682498645899826879025659784472896345833919597862324164507886203712286627135236⟩
def b102 : Box := ⟨188369812682498645899826879025659784472896345833919597862324164507886203712286627135236,188369812682498645899826879025659784472896345833919597862324164507970281620146116159492⟩
def b103 : Box := ⟨-186044729601560090250529578406201557031439146294350458739079832104386201339767679270909,-186044729601560090250529578406201557031439146294350458739079832103980858313983573598197⟩
def b104 : Box := ⟨66991083063771781234438919870961189880873407636696889869483001513852610687357315023505,66991083063771781234438919870961189880873407636696889869483001514366442945987173920464⟩
def b105 : Box := ⟨-376739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-376739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b106 : Box := ⟨-76739625364997291799653758051319568945792691667839195724648329015940563240292232318984,-76739625364997291799653758051319568945792691667839195724648329015772407424573254270472⟩
def b107 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b108 : Box := ⟨-767396253649972917996537580513195689457926916678391957246483290159405632402922323189840,-767396253649972917996537580513195689457926916678391957246483290157724074245732542704720⟩
def b109 : Box := ⟨-13031077428951366770441686684326093240319497224041557361160415751641982493906184825353,-13031077428951366770441686684326093240319497224041557361160415751613428126532872621465⟩
def b110 : Box := ⟨24243632766862498992080519439920217870582456211837725314813253376959575220596189498225,24243632766862498992080519439920217870582456211837725314813253377065519679708085397597⟩
def b111 : Box := ⟨-8729659904533226333302223178631890600155873201483952991795860103867568625986779355444,-8729659904533226333302223178631890600155873201483952991795860103781481866544402674239⟩
def b112 : Box := ⟨-20621043660287937690071008917804797684367142966519760950349034925092475537046188283509,-20621043660287937690071008917804797684367142966519760950340218717461308380736422759479⟩
def b113 : Box := ⟨10623327157157347945437594743618889180287436175565488993883462847080414115244273801544,10623327157157347945437594743618889180287436175565488993884642724778865963855310455797⟩
def b114 : Box := ⟨15926125194304345186996202052876605979107155710046243657516299844044627783945375400473,15926125194304345186996202052876605979107155710046243657517479721756527910729118275314⟩
def b115 : Box := ⟨627899120344495134753240208106003723371584418375673320206266316097178290924074006638233,627899120344495134753240208106003723371584418375673320206312833637909486050023957857548⟩
def b116 : Box := ⟨-129479351748802242367137620281647224178051790436750427525720478283275331940688420579453,-129479351748802242367137620281647224178051790436750427525655528990727617142437072963762⟩
def b117 : Box := ⟨-29479351748802242367137620281647224178051790436750427525720478283275331940688420579453,-29479351748802242367137620281647224178051790436750427525655528990727617142437072963762⟩
def b118 : Box := ⟨-13383052192943310240532387950348393143191725839378419335751253682431192335806468069571,-13383052192943310240532387950348393143191725839378419335751253682393733419230802023627⟩
def b119 : Box := ⟨-8080254155796312998973780641090676344372006304897664672118416685466978667105366470642,-8080254155796312998973780641090676344372006304897664672118416685416071472356994204110⟩
def b120 : Box := ⟨-7146865780031273554767400448324293357239412509207593856234505927646954808425590232431,-7146865780031273554767400448324293357239412509207593856218759859645779900658946498351⟩
def b121 : Box := ⟨2573447149731503818588316312518095895996465618695524147613363089646590105839486821062,2573447149731503818588316312518095895996465618695524147619032942021783770007030570401⟩
def b122 : Box := ⟨7146865780031273554767400448324293357239412509207593856218759859645779900658946498351,7146865780031273554767400448324293357239412509207593856234505927646954808425590232431⟩
def b123 : Box := ⟨-2573447149731503818588316312518095895996465618695524147619032942021783770007030570401,-2573447149731503818588316312518095895996465618695524147613363089646590105839486821062⟩
def b124 : Box := ⟨-933388375765039444206380192766382987132593795690070815899656825821198766446419972291,-933388375765039444206380192766382987132593795690070815883910757769116663931403971679⟩
def b125 : Box := ⟨10809605043211806421944071637830297247195260220682895188132220740371949649223771453226,10809605043211806421944071637830297247195260220682895188137890592784602229966981248509⟩
def b126 : Box := ⟨933388375765039444206380192766382987132593795690070815883910757769116663931403971679,933388375765039444206380192766382987132593795690070815899656825821198766446419972291⟩
def b127 : Box := ⟨925103179998216444133914996572342068746189282139049060478176478106424142484292522585598,925103179998216444133914996572342068746189282139049060478661713087359854947131820906902⟩
def b128 : Box := ⟨8634805545936081723478236030674821319029197494226439710034319599272623622060397952122,8634805545936081723478236030674821319029197494226439710184516102454318014070064019296⟩
def b129 : Box := ⟨-79378956339712062309928991082195202315632857033480239049659781282538691619263577240521,-79378956339712062309928991082195202315632857033480239049650965074907524462953811716491⟩
def b130 : Box := ⟨-70744150793775980586450755051520380996603659539253799339625461683266067997203179288399,-70744150793775980586450755051520380996603659539253799339466448972453206448883747697195⟩
def b131 : Box := ⟨18685850230090307482090995259606109942011445373859173999384090679357947087931903622556,18685850230090307482090995259606109942011445373859173999384090679408854282680275889088⟩
def b132 : Box := ⟨535164302232110455022117220011965426439577852238712776752974055419594827195658148410142,535164302232110455022117220011965426439577852238712776752974055421052813480501400882332⟩
def b133 : Box := ⟨62169757672303390910201475555386516116299753723024394842023912453574760241202893837951,62169757672303390910201475555386516116299753723024394842023912453944600496463050916663⟩
def b134 : Box := ⟨-24462881884926251130229492476610540022814699893687370699607588891247914718053173325964,-24462881884926251130229492476610540022814699893687370699607588891102388034469357755589⟩
def b135 : Box := ⟨222378270498530941122064066692223374810348952393861582650526336735922813344734948684290,222378270498530941122064066692223374810348952393861582650526336737245714374656891616329⟩
def b136 : Box := ⟨-229495070991609286940427953507325790385470260277402352230719106357941434202483602972720,-229495070991609286940427953507325790385470260277402352230719106356576196201800700995562⟩
def b137 : Box := ⟨308579884042171506717630116362699469419846328059624058392281410901471443049648949251968,308579884042171506717630116362699469419846328059624058392281410902888902574133623801466⟩
def b138 : Box := ⟨-417864883674107932840254832532985574858366606111321950093043270865911715822629719132212,-417864883674107932840254832532985574858366606111321950093043270864462399914087328130798⟩
def b139 : Box := ⟨162169757672303390910201475555386516116299753723024394842023912453574760241202893837951,162169757672303390910201475555386516116299753723024394842023912453944600496463050916663⟩
def b140 : Box := ⟨-630563142228429863087511246546176000000000000000000000000000000000000000000000000000000,-630563142228429863087511246546176000000000000000000000000000000000000000000000000000000⟩
def b141 : Box := ⟨1136028218105688766978177221471902589761847519942404573968286351360000000000000000000000,1136028218105688766978177221471902589761847519942404573968286351360000000000000000000000⟩
def b142 : Box := ⟨-767504488788093393541389775975367828729219552444283632720647803631460458137922850747172,-767504488788093393541389775975367828729219552444283632720647803631460458137922850747088⟩
def b143 : Box := ⟨172842872187373174183505617374000149480846279238018485761716361269551584335568869168150,172842872187373174183505617374000149480846279238018485761716361269551584335568869168192⟩
def b144 : Box := ⟨39348523785262328512565512184607836733147113705383847456547913200361950592371391109033,39348523785262328512565512184607836733147113705383847456547913200361950596835455078554⟩
def b145 : Box := ⟨-357695250592235131730890874179252068561500234308290866090478675001679753153959257614467,-357695250592235131730890874179252068561500234308290866090478675001679753150616535889594⟩
def b146 : Box := ⟨369142617864584784756577513174805207932518616127520593844074467066464285535790413459913,369142617864584784756577513174805207932518616127520593844074467066464285536592242873873⟩
def b147 : Box := ⟨-397043774377497460243456386363859905294647348013674713547026588202041703750794712693021,-397043774377497460243456386363859905294647348013674713547026588202041703742987926998627⟩
def b148 : Box := ⟨726837868456819916487468387354057276494018850435811459934553142068144038686406949349507,726837868456819916487468387354057276494018850435811459934553142068144038690551500488340⟩
def b149 : Box := ⟨-469142617864584784756577513174805207932518616127520593844074467066464285536592242873873,-469142617864584784756577513174805207932518616127520593844074467066464285535790413459913⟩
def b150 : Box := ⟨63811405670188579642795004661218376755961813599071218156155502091464338626840748864622,63811405670188579642795004661218376755961813599071218156155502091609865314888628404518⟩
def b151 : Box := ⟨-63811405670188579642795004661218376755961813599071218156155502091609865314888628404518,-63811405670188579642795004661218376755961813599071218156155502091464338626840748864622⟩
def b152 : Box := ⟨-643884926760954652495749945532693820127811000301223666897160513830535332843504777635314,-643884926760954652495749945532693820127811000301223666897160513829066905122192233438507⟩
def b153 : Box := ⟨643884926760954652495749945532693820127811000301223666897160513829066905122192233438507,643884926760954652495749945532693820127811000301223666897160513830535332843504777635314⟩
def b154 : Box := ⟨619422044876028401365520453056083280104996300407536296197552924937818990404139060112543,619422044876028401365520453056083280104996300407536296197552924939432944809035419879725⟩
def b155 : Box := ⟨1178711209946960144549960407553606441689838063107075394815798585160643048232942599029360,1178711209946960144549960407553606441689838063107075394815798585163331187267691995077389⟩
def b156 : Box := ⟨-1178711209946960144549960407553606441689838063107075394815798585163331187267691995077389,-1178711209946960144549960407553606441689838063107075394815798585160643048232942599029360⟩
def b157 : Box := ⟨-870131325904788637832330291190906972269991735047451336423517174261859744218043045825421,-870131325904788637832330291190906972269991735047451336423517174257754145658808975227894⟩
def b158 : Box := ⟨-760807446528497462607206942237517514434288630127947340916817485878350320235538896763256,-760807446528497462607206942237517514434288630127947340916817485876615241978794008293426⟩
def b159 : Box := ⟨760807446528497462607206942237517514434288630127947340916817485876615241978794008293426,760807446528497462607206942237517514434288630127947340916817485878350320235538896763256⟩
def b160 : Box := ⟨342942562854389529766952109704531939575922024016625390823774215010703526156164289161214,342942562854389529766952109704531939575922024016625390823774215013887920321451568632458⟩
def b161 : Box := ⟨134942835914547675160988772715916447844371541349096610851610104199200739523839281251610,134942835914547675160988772715916447844371541349096610851610104200453751634693027586316⟩
def b162 : Box := ⟨-134942835914547675160988772715916447844371541349096610851610104200453751634693027586316,-134942835914547675160988772715916447844371541349096610851610104199200739523839281251610⟩
def b163 : Box := ⟨-1361632095503989778516699605348587671428696002878611921635127191336515171319684154104267,-1361632095503989778516699605348587671428696002878611921635127191323871732507997943714707⟩
def b164 : Box := ⟨1361632095503989778516699605348587671428696002878611921635127191323871732507997943714707,1361632095503989778516699605348587671428696002878611921635127191336515171319684154104267⟩
def b165 : Box := ⟨1297820689833801198873904600687369294672734189279540703478971689232261867193109315310189,1297820689833801198873904600687369294672734189279540703478971689245050832692843405239645⟩
def b166 : Box := ⟨2492636413882034731804746115648593569738037165698383121531187286855819955924262916773662,2492636413882034731804746115648593569738037165698383121531187286878965338612713751618477⟩
def b167 : Box := ⟨-2492636413882034731804746115648593569738037165698383121531187286878965338612713751618477,-2492636413882034731804746115648593569738037165698383121531187286855819955924262916773662⟩
def b168 : Box := ⟨-1873214369006006330439225662592510289633040865290846825333634361941146348208574691505934,-1873214369006006330439225662592510289633040865290846825333634361916387011115227496893937⟩
def b169 : Box := ⟨-1608889717146982158215987392720454285729634728185493201571444414756791839249174193732983,-1608889717146982158215987392720454285729634728185493201571444414741852489096268543471780⟩
def b170 : Box := ⟨1608889717146982158215987392720454285729634728185493201571444414741852489096268543471780,1608889717146982158215987392720454285729634728185493201571444414756791839249174193732983⟩
def b171 : Box := ⟨738758391242193520383657101529547313459642993138041865147927240479992744878225497646359,738758391242193520383657101529547313459642993138041865147927240499037693590365218505089⟩
def b172 : Box := ⟨290690521293555848223090691143665825982925746747702020890843479002006772030426997297466,290690521293555848223090691143665825982925746747702020890843479009500678237292954037928⟩
def b173 : Box := ⟨-290690521293555848223090691143665825982925746747702020890843479009500678237292954037928,-290690521293555848223090691143665825982925746747702020890843479002006772030426997297466⟩
def b174 : Box := ⟨-2933194200118484797989428906142844626441769349914160410552783130957902466304936515839987,-2933194200118484797989428906142844626441769349914160410552783130882285683052325089892792⟩
def b175 : Box := ⟨2933194200118484797989428906142844626441769349914160410552783130882285683052325089892792,2933194200118484797989428906142844626441769349914160410552783130957902466304936515839987⟩
def b176 : Box := ⟨2798251364203937122828440133426928178597397808565063799701173026681831931417632062306476,2798251364203937122828440133426928178597397808565063799701173026758701726781097234588377⟩
def b177 : Box := ⟨5369575743950653565907472109793120189272527061531224179356823124437606071665419137361000,5369575743950653565907472109793120189272527061531224179356823124576031970964048279751076⟩
def b178 : Box := ⟨-5369575743950653565907472109793120189272527061531224179356823124576031970964048279751076,-5369575743950653565907472109793120189272527061531224179356823124437606071665419137361000⟩
def b179 : Box := ⟨-4071755054116852367033567509105750894599792872251683475877851435343770103770938964440887,-4071755054116852367033567509105750894599792872251683475877851435192555238972575732121355⟩
def b180 : Box := ⟨-3465830456367918136524790996323488702273326451502807654842810713126667876486769936454106,-3465830456367918136524790996323488702273326451502807654842810713037319905521746542412033⟩
def b181 : Box := ⟨3465830456367918136524790996323488702273326451502807654842810713037319905521746542412033,3465830456367918136524790996323488702273326451502807654842810713126667876486769936454106⟩
def b182 : Box := ⟨1592616087361911806085565333730978412640285586211960829509176351096173557313171850906099,1592616087361911806085565333730978412640285586211960829509176351210280865371542439560169⟩
def b183 : Box := ⟨-23931180605736140099239717896681416774622569530699505934090172038382924905509480385817,-23931180605736140099239717896681416774622569530699505934090172038299922379771652687420⟩
def b184 : Box := ⟨208232699109361504869205703302123103632868452938848836740296612474317781128149203901739,208232699109361504869205703302123103632868452938848836740296612476022530312043033798704⟩
def b185 : Box := ⟨448282313779428000350117653481078416966736477865187147280085790302169577848663898951732,448282313779428000350117653481078416966736477865187147280085790309649594764014734063484⟩
def b186 : Box := ⟨974419055823893249392194547742810016088816114432666995003453721818155451063905917578810,974419055823893249392194547742810016088816114432666995003453721857722612998296585560220⟩
def b187 : Box := ⟨642564221449551631559256205482383847128408086093975526957331242299089333764713237815049,642564221449551631559256205482383847128408086093975526957331242307301461046199841933541⟩
def b188 : Box := ⟨-642564221449551631559256205482383847128408086093975526957331242307301461046199841933541,-642564221449551631559256205482383847128408086093975526957331242299089333764713237815049⟩
def b189 : Box := ⟨-23142176573523230193735752426300567023411785686439230759778317369482470642060781820998,-23142176573523230193735752426300567023411785686439230759778317359656388955677817935324⟩
def b190 : Box := ⟨1383309044042122345413351844917474344899849680521499006411302498004352063047811093695736,1383309044042122345413351844917474344899849680521499006411302498033788110924782291541025⟩
def b191 : Box := ⟨-1383309044042122345413351844917474344899849680521499006411302498033788110924782291541025,-1383309044042122345413351844917474344899849680521499006411302498004352063047811093695736⟩
def b192 : Box := ⟨-85488354208321146539447244230105050227115491241958302932330808801526243731672976230836,-85488354208321146539447244230105050227115491241958302932330808759301230354967688456091⟩
def b193 : Box := ⟨3006861192546192230842905735749434679948794137767739517585761914069686022588205531146268,3006861192546192230842905735749434679948794137767739517585761914205594320719295891563406⟩
def b194 : Box := ⟨-3006861192546192230842905735749434679948794137767739517585761914205594320719295891563406,-3006861192546192230842905735749434679948794137767739517585761914069686022588205531146268⟩
def b195 : Box := ⟨-208609828342255108014465602322506501351396329202675717884588887523762389301663829256930,-208609828342255108014465602322506501351396329202675717884588887310984295807108296557891⟩
def b196 : Box := ⟨-50939719228916982651726539140724932988809047049114779114939906939363757387078607701259,-50939719228916982651726539140724932988809047049114779114939906938643692466637496622489⟩
def b197 : Box := ⟨50939719228916982651726539140724932988809047049114779114939906938643692466637496622489,50939719228916982651726539140724932988809047049114779114939906939363757387078607701259⟩
def b198 : Box := ⟨-12871686441271596991068465520493443767152766549956439041215595152966172848251131782029,-12871686441271596991068465520493443767152766549956439041215595152100581239762141163363⟩
def b199 : Box := ⟨-109662772930875948014473259770987437591151691273521925845520018190293739078173756206509,-109662772930875948014473259770987437591151691273521925845520018187811540990862981955328⟩
def b200 : Box := ⟨109662772930875948014473259770987437591151691273521925845520018187811540990862981955328,109662772930875948014473259770987437591151691273521925845520018190293739078173756206509⟩
def b201 : Box := ⟨-25280062983671727146515512944929010253219850075574685006090086012642210643830045630988,-25280062983671727146515512944929010253219850075574685006090086008907000445665525045101⟩
def b202 : Box := ⟨-238370982690412596166802460586075815611959633231711780690630501370320729464567517069985,-238370982690412596166802460586075815611959633231711780690630501359223421639190786766054⟩
def b203 : Box := ⟨238370982690412596166802460586075815611959633231711780690630501359223421639190786766054,238370982690412596166802460586075815611959633231711780690630501370320729464567517069985⟩
def b204 : Box := ⟨-52319538603143252056288230557590010370966113515990240200212977650277256598102167271874,-52319538603143252056288230557590010370966113515990240200212977631686042565859480227481⟩
def b205 : Box := ⟨337690463540148213794008361348095635775923650170872231151249540566615855899408417898480,337690463540148213794008361348095635775923650170872231151249540570150571865770788975621⟩
def b206 : Box := ⟨-337690463540148213794008361348095635775923650170872231151249540570150571865770788975621,-337690463540148213794008361348095635775923650170872231151249540566615855899408417898480⟩
def b207 : Box := ⟨5252099314241315972943748356436303799998373845753159672524674440552954290393500185593,5252099314241315972943748356436303799998373845753159672524674447272064422043150733978⟩
def b208 : Box := ⟨726978341943893100547548751501601193731026891812538347708557916372956335342622209517599,726978341943893100547548751501601193731026891812538347708557916386744589101661936704307⟩
def b209 : Box := ⟨-726978341943893100547548751501601193731026891812538347708557916386744589101661936704307,-726978341943893100547548751501601193731026891812538347708557916372956335342622209517599⟩
def b210 : Box := ⟨11780049298300419836108350027946119728616101325503517439369324093248155776563560942052,11780049298300419836108350027946119728616101325503517439369324126081358247743008987490⟩
def b211 : Box := ⟨1580213021542354384457929244888584132839820300313498035775156881028553921213929082585518,1580213021542354384457929244888584132839820300313498035775156881096323685764100998948012⟩
def b212 : Box := ⟨-1580213021542354384457929244888584132839820300313498035775156881096323685764100998948012,-1580213021542354384457929244888584132839820300313498035775156881028553921213929082585518⟩
def b213 : Box := ⟨12403065819557421627636088842394279800465285898462793734019469999849871549070851958087,12403065819557421627636088842394279800465285898462793734019470181726944157613356974651⟩
def b214 : Box := ⟨-432111472671110633239175981003169097574916711472787566710975731957342607226293654590980,-432111472671110633239175981003169097574916711472787566710975731773869690813265203467609⟩
def b215 : Box := ⟨369404986331871888072096342741100090362664683766675026671666870678115279878285393837413,369404986331871888072096342741100090362664683766675026671666871017422383675446820078481⟩
def b216 : Box := ⟨901427001386394485223363552406778606726294700894324486119274450167813845554878942685899,901427001386394485223363552406778606726294700894324486119274451469994934859463355260945⟩
def b217 : Box := ⟨769221973683424781869204017997983232661140455358787899153302803025134185049619644223399,769221973683424781869204017997983232661140455358787899153302803737979954046007422201993⟩
def b218 : Box := ⟨-769221973683424781869204017997983232661140455358787899153302803737979954046007422201993,-769221973683424781869204017997983232661140455358787899153302803025134185049619644223399⟩
def b219 : Box := ⟨-320939659903996781519086364516904815694403977493600751873217013435810376197343523250261,-320939659903996781519086364516904815694403977493600751873217012715484590285604910159915⟩
def b220 : Box := ⟨1877065775487470789381282871328091857252883723200296151211237803733096454231064665404267,1877065775487470789381282871328091857252883723200296151211237806460030353231219136526000⟩
def b221 : Box := ⟨-1877065775487470789381282871328091857252883723200296151211237806460030353231219136526000,-1877065775487470789381282871328091857252883723200296151211237803733096454231064665404267⟩
def b222 : Box := ⟨-902646719663577539989088323585281841164067608767629156207784084641874902167313218947190,-902646719663577539989088323585281841164067608767629156207784081875373841232768079844047⟩
def b223 : Box := ⟨-47548651539060749906200961621662620537464262347475823933222256687083367960707102120641,-47548651539060749906200961621662620537464262347475823933222256640211282923947944971381⟩
def b224 : Box := ⟨47548651539060749906200961621662620537464262347475823933222256640211282923947944971381,47548651539060749906200961621662620537464262347475823933222256687083367960707102120641⟩
def b225 : Box := ⟨22268588555389022759685448676733610284244412271901138927132170627569072280117899340393,22268588555389022759685448676733610284244412271901138927132170678176367515041577075540⟩
def b226 : Box := ⟨-116028857115413669585711577332903483671537452894022584377144520697796962576525408102640,-116028857115413669585711577332903483671537452894022584377144520522381619383049862632234⟩
def b227 : Box := ⟨116028857115413669585711577332903483671537452894022584377144520522381619383049862632234,116028857115413669585711577332903483671537452894022584377144520697796962576525408102640⟩
def b228 : Box := ⟨63709318512270417529423346775313473300571339378032344176931542872104362784947695360360,63709318512270417529423346775313473300571339378032344176931543066110920010665927875159⟩
def b229 : Box := ⟨19401516753909470433662897122121131632709028988053635899362282937634058650251623060077,19401516753909470433662897122121131632709028988053635899362282980275532585398219350813⟩
def b230 : Box := ⟨-19401516753909470433662897122121131632709028988053635899362282980275532585398219350813,-19401516753909470433662897122121131632709028988053635899362282937634058650251623060077⟩
def b231 : Box := ⟨-7621467455609050597554547094175011904092927662550118459992958887027376808834658408761,-7621467455609050597554547094175011904092927662550118459992958811552700402508614072587⟩
def b232 : Box := ⟨47343841358200882586523342341510761244185018714295718566406525870169008792701946650897,47343841358200882586523342341510761244185018714295718566406525999128725833826990689513⟩
def b233 : Box := ⟨-47343841358200882586523342341510761244185018714295718566406525999128725833826990689513,-47343841358200882586523342341510761244185018714295718566406525870169008792701946650897⟩
def b234 : Box := ⟨-34940775538643460958887253499116481443719732815832924832387055999278854284756138731426,-34940775538643460958887253499116481443719732815832924832387055688442064635088589676246⟩
def b235 : Box := ⟨449063036713208708264496451480782856733724895168518841775006281696520199395731134026942,449063036713208708264496451480782856733724895168518841775006282717054824727296627086977⟩
def b236 : Box := ⟨286095000380491977092982227377381288544256135127732544774688307190105003090310076948416,286095000380491977092982227377381288544256135127732544774688308711492395371362005993111⟩
def b237 : Box := ⟨-918192321223489249331240634899109666608730030296173009159668272569003075027211055112233,-918192321223489249331240634899109666608730030296173009159668265625451492473147202318438⟩
def b238 : Box := ⟨918192321223489249331240634899109666608730030296173009159668265625451492473147202318438,918192321223489249331240634899109666608730030296173009159668272569003075027211055112233⟩
def b239 : Box := ⟨15545601559911709342152311313827825444662421528543852951884180983576590305833983371248,15545601559911709342152311313827825444662421528543852951884190693629233794442975268186⟩
def b240 : Box := ⟨-1441221382781932235141659645636062491912826350333841502925306448178106455234200417810545,-1441221382781932235141659645636062491912826350333841502925306441668089251049006408411786⟩
def b241 : Box := ⟨1441221382781932235141659645636062491912826350333841502925306441668089251049006408411786,1441221382781932235141659645636062491912826350333841502925306448178106455234200417810545⟩
def b242 : Box := ⟨1056849197051725214154064144132382253045707184753556098595408284928008976237075134110888,1056849197051725214154064144132382253045707184753556098595408291518830524647242446964272⟩
def b243 : Box := ⟨-1056849197051725214154064144132382253045707184753556098595408291518830524647242446964272,-1056849197051725214154064144132382253045707184753556098595408284928008976237075134110888⟩
def b244 : Box := ⟨-155422195665330728930700591725603646319412483859231612476133841351016679092363504278373,-155422195665330728930700591725603646319412483859231612476133833458014041377611778849943⟩
def b245 : Box := ⟨1658861249391917467489260871133226192180963977180785696276533694846487290253013140139579,1658861249391917467489260871133226192180963977180785696276533700140095867566274827416644⟩
def b246 : Box := ⟨-1658861249391917467489260871133226192180963977180785696276533700140095867566274827416644,-1658861249391917467489260871133226192180963977180785696276533694846487290253013140139579⟩
def b247 : Box := ⟨-21804637346123785512418765717713133948158809061507799283707542144937418523857400477353,-21804637346123785512418765717713133948158809061507799283707541813056097795564241563216⟩
def b248 : Box := ⟨21804637346123785512418765717713133948158809061507799283707541813056097795564241563216,21804637346123785512418765717713133948158809061507799283707542144937418523857400477353⟩
def b249 : Box := ⟨-13136138192519675446468487781403347495560923754325125548679514186222756489191897168210,-13136138192519675446468487781403347495560923754325125548679513543504646111231189198893⟩
def b250 : Box := ⟨-34225193198266924495102885205885800758932654492353404161737461974351963263569652837515,-34225193198266924495102885205885800758932654492353404161737461557643375100987235289005⟩
def b251 : Box := ⟨34225193198266924495102885205885800758932654492353404161737461557643375100987235289005,34225193198266924495102885205885800758932654492353404161737461974351963263569652837515⟩
def b252 : Box := ⟨-761258739322220471107897653662845758088292329588193712874944529633194699640023593873728,-761258739322220471107897653662845758088292329588193712874944492386724597452624325068566⟩
def b253 : Box := ⟨-260542274271721138026546169038784578800230874361368028910155066888890229896083854628790,-260542274271721138026546169038784578800230874361368028910155050968983332993819921014629⟩
def b254 : Box := ⟨-40502863853414125383978682528544961553240221060155149811975368097900524121423122005620,-40502863853414125383978682528544961553240221060155149811975340324263238893492634473657⟩
def b255 : Box := ⟨40502863853414125383978682528544961553240221060155149811975340324263238893492634473657,40502863853414125383978682528544961553240221060155149811975368097900524121423122005620⟩
def b256 : Box := ⟨1481724246635346360525638328164607453466066571393996652737281781992352489942499042885443,1481724246635346360525638328164607453466066571393996652737281816276006979355623539816165⟩
def b257 : Box := ⟨404940523309497069584505172712647673218803536843214947372355360879521315168660691211776,404940523309497069584505172712647673218803536843214947372355406187198742839531274326257⟩
def b258 : Box := ⟨-404940523309497069584505172712647673218803536843214947372355406187198742839531274326257,-404940523309497069584505172712647673218803536843214947372355360879521315168660691211776⟩
def b259 : Box := ⟨-2063801772701414537073766043845873865399767514024000643648889106327294610405806101742901,-2063801772701414537073766043845873865399767514024000643648889055726008605421673831351355⟩
def b260 : Box := ⟨-745398420569023040376539382193147181327911502585727447409123361028578004006703858944030,-745398420569023040376539382193147181327911502585727447409123311518662994407919051532752⟩
def b261 : Box := ⟨745398420569023040376539382193147181327911502585727447409123311518662994407919051532752,745398420569023040376539382193147181327911502585727447409123361028578004006703858944030⟩
def b262 : Box := ⟨1194461457282231748641035833673930038061636397754246289184129593215183193803650185559694,1194461457282231748641035833673930038061636397754246289184129643745632828734000486031007⟩
def b263 : Box := ⟨-9343206968744369961436691917162748301258428085328910422172488419036205400992869173177862,-9343206968744369961436691917162748301258428085328910422172488202856116381811308973398003⟩
def b264 : Box := ⟨-11407008741445784498510457961008622166658195599352911065821377525363500011398675274920763,-11407008741445784498510457961008622166658195599352911065821377258582124987232982804749358⟩
def b265 : Box := ⟨13013573307312077347196565307436413557007336965112965394131528210997788164255092405973046,13013573307312077347196565307436413557007336965112965394131528530070847205277761793295157⟩
def b266 : Box := ⟨14208034764594309095837601141110343595068973362867211683315657804212971358058742591532740,14208034764594309095837601141110343595068973362867211683315658173816480034011762279326164⟩
def b267 : Box := ⟨-7531833697746334993455351471704750348294677219767044346848950306369540172971156724083968,-7531833697746334993455351471704750348294677219767044346848949987743149172800173439250389⟩
def b268 : Box := ⟨-7792375972018056131481897640743534927094908094128412375759105373258430402867240578712758,-7792375972018056131481897640743534927094908094128412375759105038712132505793993360265018⟩
def b269 : Box := ⟨1642883551481178785822326952902611521719971740964584519639923109965267011095044711037600,1642883551481178785822326952902611521719971740964584519639923210350332180042482368220950⟩
def b270 : Box := ⟨16832805556291466303892847686451952549081693652779070992984158773610486431369865598573065,16832805556291466303892847686451952549081693652779070992984159163082475628960754184095843⟩
def b271 : Box := ⟨31040840320885775399730448827562296144150667015646282676299816577823457789428608190105805,31040840320885775399730448827562296144150667015646282676299817336898955662972516463422007⟩
def b272 : Box := ⟨-23445370503653496672753942459067822740463492965627055389416657587315012483198313151884317,-23445370503653496672753942459067822740463492965627055389416657012470124742213808884023613⟩
def b273 : Box := ⟨-31237746475671552804235840099811357667558401059755467765175762960573442886065553730597075,-31237746475671552804235840099811357667558401059755467765175762051182257248007802244288631⟩
def b274 : Box := ⟨13569419209122580150948156364822455080444664063213068242431524116107529327094544420381823,13569419209122580150948156364822455080444664063213068242431524690147695915586317647670468⟩
def b275 : Box := ⟨15212302760603758936770483317725066602164635804177652762071447226072796338189589131419423,15212302760603758936770483317725066602164635804177652762071447900498028095628800015891418⟩
def b276 : Box := ⟨-2959833755821070039386975548050811134410745423359255118083799309868651906403480010164375,-2959833755821070039386975548050811134410745423359255118083799129014017261440040540060920⟩
def b277 : Box := ⟨-11372300104387843209613027608711854312157507956541072598701472411165984986801221597063034,-11372300104387843209613027608711854312157507956541072598701472148037397859954790126470156⟩
def b278 : Box := ⟨-42610046580059396013848867708523211979715909016296540363877235371739427872866775327660109,-42610046580059396013848867708523211979715909016296540363877234199219655107962592370758787⟩
def b279 : Box := ⟨15839771245171600837975515635160873571342993362596186511693401576407501256027152205184554,15839771245171600837975515635160873571342993362596186511693401964774642728781663120561486⟩
def b280 : Box := ⟨31052074005775359774745998952885940173507629166773839273764848802480297594216741336603977,31052074005775359774745998952885940173507629166773839273764849865272670824410463136452904⟩
def b281 : Box := ⟨-9167545301484803330620307014816387379897246939567626479675896206219858668441326155265629,-9167545301484803330620307014816387379897246939567626479675895818396389515544136625380414⟩
def b282 : Box := ⟨-12127379057305873370007282562867198514307992362926881597759695516088510574844806165430004,-12127379057305873370007282562867198514307992362926881597759694947410406776984177165441334⟩
def b283 : Box := ⟨1999673650226045500116338869937158528508113621501642902256597151173673954292978871314303,1999673650226045500116338869937158528508113621501642902256597273359673998903122047835361⟩
def b284 : Box := ⟨2561054745781249770247271490911309005619129778461791699951633848433980059897238439107449,2561054745781249770247271490911309005619129778461791699951633907690833170194190407457982⟩
def b285 : Box := ⟨33613128751556609544993270443797249179126758945235630973716482650914277654113979775711426,33613128751556609544993270443797249179126758945235630973716483772963503994604653543910886⟩
def b286 : Box := ⟨-3567134260191047760869900134127799829019171834740543581459102863927927346107657047794430,-3567134260191047760869900134127799829019171834740543581459102776467211251345783922157239⟩
def b287 : Box := ⟨-15694513317496921130877182696994998343327164197667425179218798380016437920952463213224434,-15694513317496921130877182696994998343327164197667425179218797723877618028329961087598573⟩
def b288 : Box := ⟨2064541489937762846955262942415812938528892489422322525695454582197940849835802873680339,2064541489937762846955262942415812938528892489422322525695454669536221328043442942842712⟩
def b289 : Box := ⟨4064215140163808347071601812352971467037006110923965427952051733371614804128781744994642,4064215140163808347071601812352971467037006110923965427952051942895895326946564990678073⟩
def b290 : Box := ⟨-450328750113546228188985510644453205486866866243371028111800732124762309144497652243427,-450328750113546228188985510644453205486866866243371028111800704608337978982910756579824⟩
def b291 : Box := ⟨-177197715350303292817741066489660947900157493722805444595551039208818118819064902420504,-177197715350303292817741066489660947900157493722805444595551028381511346391619563712126⟩
def b292 : Box := ⟨177197715350303292817741066489660947900157493722805444595551028381511346391619563712126,177197715350303292817741066489660947900157493722805444595551039208818118819064902420504⟩
def b293 : Box := ⟨-42432848864709092721031126642033551031815751522573734919281684343357916526475155763947983,-42432848864709092721031126642033551031815751522573734919281683160010836989143527468338283⟩
def b294 : Box := ⟨1788002266557832824060938152899109338445807553540564508232976458359342169488365673411339,1788002266557832824060938152899109338445807553540564508232976567611591903725109778857657⟩
def b295 : Box := ⟨-1788002266557832824060938152899109338445807553540564508232976567611591903725109778857657,-1788002266557832824060938152899109338445807553540564508232976458359342169488365673411339⟩
def b296 : Box := ⟨31825126484998776720932332290898139840680951391695066465483506083302685750388869996853769,31825126484998776720932332290898139840680951391695066465483507314604161825116287870499547⟩
def b297 : Box := ⟨-3273159888373538404350999376601334844970328919987936929333832962012758954610168673586093,-3273159888373538404350999376601334844970328919987936929333832762012966877711238775454459⟩
def b298 : Box := ⟨3273159888373538404350999376601334844970328919987936929333832762012966877711238775454459,3273159888373538404350999376601334844970328919987936929333832962012758954610168673586093⟩
def b299 : Box := ⟨-12421353429123382726526183320393663498356835277679488249884965618003471043241224437769975,-12421353429123382726526183320393663498356835277679488249884964761864859073719792414012480⟩
def b300 : Box := ⟨2112684087279555101296787800836339659911545726413548893808208036643474033597403422335069,2112684087279555101296787800836339659911545726413548893808208165734747478848621449392367⟩
def b301 : Box := ⟨-2112684087279555101296787800836339659911545726413548893808208165734747478848621449392367,-2112684087279555101296787800836339659911545726413548893808208036643474033597403422335069⟩
def b302 : Box := ⟨1951531052884253245774814011516631807125460384510416534143843567636867325280160295602275,1951531052884253245774814011516631807125460384510416534143843906252421293349161568343004⟩
def b303 : Box := ⟨767898660520940739316622539373553336445291348324628878641822385477997409825361714527066,767898660520940739316622539373553336445291348324628878641822518718219203635906726169130⟩
def b304 : Box := ⟨-767898660520940739316622539373553336445291348324628878641822518718219203635906726169130,-767898660520940739316622539373553336445291348324628878641822385477997409825361714527066⟩
def b305 : Box := ⟨30272941660364834660413826288188742807705375667321653797657994059105238585792701463936675,30272941660364834660413826288188742807705375667321653797657994951420958253147154748894941⟩
def b306 : Box := ⟨-7748432550520555099242256815694500533966059378668247537445619303179099584518805882482993,-7748432550520555099242256815694500533966059378668247537445617958727123480273420239256061⟩
def b307 : Box := ⟨7748432550520555099242256815694500533966059378668247537445617958727123480273420239256061,7748432550520555099242256815694500533966059378668247537445619303179099584518805882482993⟩
def b308 : Box := ⟨-34684416314188537621788869826339050497849692143905487381836066384630793046201735524691922,-34684416314188537621788869826339050497849692143905487381836063856831737404624721585855290⟩
def b309 : Box := ⟨14184466707056841325323316449057063978837745353778610496505342322912593437436763373788878,14184466707056841325323316449057063978837745353778610496505344784098668162283066046458712⟩
def b310 : Box := ⟨-14184466707056841325323316449057063978837745353778610496505344784098668162283066046458712,-14184466707056841325323316449057063978837745353778610496505342322912593437436763373788878⟩
def b311 : Box := ⟨17640659777941935395609015841841075861843206037916455968978161299204017588105803950395057,17640659777941935395609015841841075861843206037916455968978164991691568387679524496710669⟩
def b312 : Box := ⟨-9155463869941480211172496184252748588442437707945408371845391905890209074749328458487853,-9155463869941480211172496184252748588442437707945408371845390317300334692268865144662158⟩
def b313 : Box := ⟨9155463869941480211172496184252748588442437707945408371845390317300334692268865144662158,9155463869941480211172496184252748588442437707945408371845391905890209074749328458487853⟩
def b314 : Box := ⟨-3265889559181902515353687136140914909914397569734079878039575300703136350972359293107817,-3265889559181902515353687136140914909914397569734079878039572855974649998970463955524627⟩
def b315 : Box := ⟨-1285079329995089922172093107273719959297703447541585876674156184924561991419252333552968,-1285079329995089922172093107273719959297703447541585876674155222959992053972296449384885⟩
def b316 : Box := ⟨1285079329995089922172093107273719959297703447541585876674155222959992053972296449384885,1285079329995089922172093107273719959297703447541585876674156184924561991419252333552968⟩
def b317 : Box := ⟨-10121929411450694576338364853734902207360492151811325189147222302403507957426378825535878,-10121929411450694576338364853734902207360492151811325189147221073657562995813730471196390⟩
def b318 : Box := ⟨12967011172776439412229104332041539158721748150063686545978405762913817352087612361760083,12967011172776439412229104332041539158721748150063686545978415469556072846193768987632786⟩
def b319 : Box := ⟨-12967011172776439412229104332041539158721748150063686545978415469556072846193768987632786,-12967011172776439412229104332041539158721748150063686545978405762913817352087612361760083⟩
def b320 : Box := ⟨17305930487588395248184721956147203648983627517257967251679578589549165739598932476303889,17305930487588395248184721956147203648983627517257967251679589188507140901059542387134858⟩
def b321 : Box := ⟨-23737722058111572441262828764466034299186669069184409685302416130081058569114270504378838,-23737722058111572441262828764466034299186669069184409685302398360868638811410732951614625⟩
def b322 : Box := ⟨23737722058111572441262828764466034299186669069184409685302398360868638811410732951614625,23737722058111572441262828764466034299186669069184409685302416130081058569114270504378838⟩
def b323 : Box := ⟨-10946694256076965180526041061873016198663023074721077696533668023762154234791002573077297,-10946694256076965180526041061873016198663023074721077696533647726750678835510451081476452⟩
def b324 : Box := ⟨15321679774512125466559504675839130009677021936396388894037720676889463512265880994764053,15321679774512125466559504675839130009677021936396388894037732146152684065312113143406838⟩
def b325 : Box := ⟨-15321679774512125466559504675839130009677021936396388894037732146152684065312113143406838,-15321679774512125466559504675839130009677021936396388894037720676889463512265880994764053⟩
def b326 : Box := ⟨2318980003429809929049511166001945852166184101520067074940429153051333522793690806988219,2318980003429809929049511166001945852166184101520067074940444314802104875413643501946616⟩
def b327 : Box := ⟨912484398225055921462027609409825140919477966425727112368668177486306088548884217506303,912484398225055921462027609409825140919477966425727112368674143411414616532628552510663⟩
def b328 : Box := ⟨-912484398225055921462027609409825140919477966425727112368674143411414616532628552510663,-912484398225055921462027609409825140919477966425727112368668177486306088548884217506303⟩
def b329 : Box := ⟨569239848410290439063610718754782312546588604968269540368607638580937873409870490374780,569239848410290439063610718754782312546588604968269540368613638789700890806739322309862⟩
def b330 : Box := ⟨-9207365732677137399826051743885967263165427516974240306843710077247150209206584282390794,-9207365732677137399826051743885967263165427516974240306843649878459625921248348127351147⟩
def b331 : Box := ⟨9207365732677137399826051743885967263165427516974240306843649878459625921248348127351147,9207365732677137399826051743885967263165427516974240306843710077247150209206584282390794⟩
def b332 : Box := ⟨-914563678773557176512313109848934944195064634837084882303572423943882036178030698184731,-914563678773557176512313109848934944195064634837084882303510996410412786607146188805596⟩
def b333 : Box := ⟨16855224826869119879784928886016477158227820414519555449680548622887373312811288008281845,16855224826869119879784928886016477158227820414519555449680658824233500547742237362199974⟩
def b334 : Box := ⟨-16855224826869119879784928886016477158227820414519555449680658824233500547742237362199974,-16855224826869119879784928886016477158227820414519555449680548622887373312811288008281845⟩
def b335 : Box := ⟨450705660719275368399793070130726490755807102738411801998919765315665191856695114103915,450705660719275368399793070130726490755807102738411801999040565619767588248254378853013⟩
def b336 : Box := ⟨-10879323495846848330470415917542280888148054965491109330146067205199869830481925134266459,-10879323495846848330470415917542280888148054965491109330145996074965387002905514905425220⟩
def b337 : Box := ⟨10879323495846848330470415917542280888148054965491109330145996074965387002905514905425220,10879323495846848330470415917542280888148054965491109330146067205199869830481925134266459⟩
def b338 : Box := ⟨-67370760230116850055625144330735310514968109229968366387671948796767231885487667652077,-67370760230116850055625144330735310514968109229968366387580521550809005028525947209993⟩
def b339 : Box := ⟨-26509399613459582190646188813996396789377190877989684745571828055393354182746685709354,-26509399613459582190646188813996396789377190877989684745535852783771270994028969550558⟩
def b340 : Box := ⟨26509399613459582190646188813996396789377190877989684745535852783771270994028969550558,26509399613459582190646188813996396789377190877989684745571828055393354182746685709354⟩
def b341 : Box := ⟨267491409244469934886174854657794976881159088751199199054057648929874217421943468957439,267491409244469934886174854657794976881159088751199199054420655118036159335028200923099⟩
def b342 : Box := ⟨-267491409244469934886174854657794976881159088751199199054420655118036159335028200923099,-267491409244469934886174854657794976881159088751199199054057648929874217421943468957439⟩
def b343 : Box := ⟨301748439165820504177435864096987335665429516217070341314186983462901714074842289451681,301748439165820504177435864096987335665429516217070341314555989859826673384795853352423⟩
def b344 : Box := ⟨-489676197619736257473254972693311313282149633661928119561842708965926048068825950483851,-489676197619736257473254972693311313282149633661928119561178181120214497939656592191592⟩
def b345 : Box := ⟨489676197619736257473254972693311313282149633661928119561178181120214497939656592191592,489676197619736257473254972693311313282149633661928119561842708965926048068825950483851⟩
def b346 : Box := ⟨-424887481153820919039058137155623630912915001175156762742394242823667538238374105993139,-424887481153820919039058137155623630912915001175156762741668287444486738538320238321745⟩
def b347 : Box := ⟨316064948218842754833351451180248043705335845018686971640236906524920556540268039994704,316064948218842754833351451180248043705335845018686971640665830700050474802032102922182⟩
def b348 : Box := ⟨-316064948218842754833351451180248043705335845018686971640665830700050474802032102922182,-316064948218842754833351451180248043705335845018686971640236906524920556540268039994704⟩
def b349 : Box := ⟨134640712500432613566441618950478447050471257719724830358253934615614717054663011181733,134640712500432613566441618950478447050471257719724830358803659094847031707986338858309⟩
def b350 : Box := ⟨-19674261892631164256282756092303918366573556852691923728273956600180975298417727539277,-19674261892631164256282756092303918366573556852691923728273956600180975296185695554516⟩
def b351 : Box := ⟨33333333333333333333333333333333333333333333333333333333333333333333333333333333333333,33333333333333333333333333333333333333333333333333333333333333333333333333333333333334⟩
def b352 : Box := ⟨119231750197411710576963624726417356187166744769430288696826225000559917716872178629863,119231750197411710576963624726417356187166744769430288696826225000559917717986419204825⟩
def b353 : Box := ⟨-92285654466146196189144378293701301983129654031880148461018616766616071384148060718469,-92285654466146196189144378293701301983129654031880148461018616766616071383947603364978⟩
def b354 : Box := ⟨20000000000000000000000000000000000000000000000000000000000000000000000000000000000000,20000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b355 : Box := ⟨-13116174595087442837521837394869278911049037901794615818849304400120650198945151692852,-13116174595087442837521837394869278911049037901794615818849304400120650197457130369677⟩
def b356 : Box := ⟨89423812648058782932722718544813017140375058577072716522619668750419938287654133972398,89423812648058782932722718544813017140375058577072716522619668750419938288489814403617⟩
def b357 : Box := ⟨-73828523572916956951315502634961041586503723225504118768814893413292857107318448574775,-73828523572916956951315502634961041586503723225504118768814893413292857107158082691982⟩
def b358 : Box := ⟨13116174595087442837521837394869278911049037901794615818849304400120650197457130369677,13116174595087442837521837394869278911049037901794615818849304400120650198945151692852⟩
def b359 : Box := ⟨-89423812648058782932722718544813017140375058577072716522619668750419938288489814403617,-89423812648058782932722718544813017140375058577072716522619668750419938287654133972398⟩
def b360 : Box := ⟨73828523572916956951315502634961041586503723225504118768814893413292857107158082691982,73828523572916956951315502634961041586503723225504118768814893413292857107318448574775⟩
def b361 : Box := ⟨-16666666666666666666666666666666666666666666666666666666666666666666666666666666666667,-16666666666666666666666666666666666666666666666666666666666666666666666666666666666666⟩
def b362 : Box := ⟨132347924792499153414485462121286635098215782671224904515675529400680567914329308999540,132347924792499153414485462121286635098215782671224904515675529400680567916931570897677⟩
def b363 : Box := ⟨-181709467114204979121867096838514319123504712608952864983638285517036009672637875122086,-181709467114204979121867096838514319123504712608952864983638285517036009671601737337376⟩
def b364 : Box := ⟨93828523572916956951315502634961041586503723225504118768814893413292857107158082691982,93828523572916956951315502634961041586503723225504118768814893413292857107318448574775⟩
def b365 : Box := ⟨-291518308809654155032541846955775769079061962882806880448425106525957431003975789110085,-291518308809654155032541846955775769079061962882806880448425099780901460358963529768412⟩
def b366 : Box := ⟨406037765706040838322273384103391767947214198673537614591210623689415878591771674661061,406037765706040838322273384103391767947214198673537614591210633644845408297735976733209⟩
def b367 : Box := ⟨-235001475312244993583448109275768180600566601577082609006574336383509935596805730990936,-235001475312244993583448109275768180600566601577082609006574326442016938869859802676378⟩
def b368 : Box := ⟨51259769381235802098974781071733956272398679981885747912034150323559542448253178313878,51259769381235802098974781071733956272398679981885747912034153455683718413671168752499⟩
def b369 : Box := ⟨1961031291569172868887520311885843663862756706272259791789727247325917067607946100934829,1961031291569172868887520311885843663862756706272259791789727292699622327415246089809984⟩
def b370 : Box := ⟨2367069057275213707209793695989235431809970904945797406380937871015332946199717775595890,2367069057275213707209793695989235431809970904945797406380937926344467735712982066543193⟩
def b371 : Box := ⟨-2731398818001132435263193447824174352927539435271290778374641311122190794785833706399827,-2731398818001132435263193447824174352927539435271290778374641244152438848818329383596703⟩
def b372 : Box := ⟨-2966400293313377428846641557099942533528106036848373387381215647505700730382639437390763,-2966400293313377428846641557099942533528106036848373387381215570594455787688189186273081⟩
def b373 : Box := ⟨1580844951159277477019321656517750343227577052900347374447475224962737155128138800761478,1580844951159277477019321656517750343227577052900347374447475291838738635308504858109797⟩
def b374 : Box := ⟨1632104720540513279118296437589484299499975732882233122359509375286296697576391979075356,1632104720540513279118296437589484299499975732882233122359509445294422353722176026862296⟩
def b375 : Box := ⟨-344822293205804363137545210543154901434088228055956913669491849265258181029010023402320,-344822293205804363137545210543154901434088228055956913669491828195591774074136023606601⟩
def b376 : Box := ⟨-2692433232663056171828575644598032925708343607122716602637223224397320039371436808906318,-2692433232663056171828575644598032925708343607122716602637223162100674159368283700855162⟩
def b377 : Box := ⟨-5658833525976433600675217201697975459236449643971089990018438871903020769754076246297081,-5658833525976433600675217201697975459236449643971089990018438732695129947056472887128243⟩
def b378 : Box := ⟨3750123203469256240407631184760373456873254521891956309271480102267492136673281503246730,3750123203469256240407631184760373456873254521891956309271480194214819289286113633707068⟩
def b379 : Box := ⟨5382227924009769519525927622349857756373230254774189431630989477553788834249673482322086,5382227924009769519525927622349857756373230254774189431630989639509241643008289660569364⟩
def b380 : Box := ⟨-2170449548912110454068328196759599261126130838258337392366834393856686128924734920432057,-2170449548912110454068328196759599261126130838258337392366834302038075366868683845972260⟩
def b381 : Box := ⟨-2515271842117914817205873407302754162560219066314294306036326243121944309953744943834377,-2515271842117914817205873407302754162560219066314294306036326130233667140942819869578861⟩
def b382 : Box := ⟨473429978186374861570028196583058525461663169118804082306774659620137963273236139932284,473429978186374861570028196583058525461663169118804082306774688548115950714605369412594⟩
def b383 : Box := ⟨1390279984039872150248492732962151940573858961366739489762768577595820169061944520607668,1390279984039872150248492732962151940573858961366739489762768609763667003320716816846355⟩
def b384 : Box := ⟨6772507908049641669774420355312009696947089216140928921393758055149609003311618002929754,6772507908049641669774420355312009696947089216140928921393758249272908646329006477415719⟩
def b385 : Box := ⟨-1936434732797424773911851441524325634000919138625005754958661443421938039957646294167655,-1936434732797424773911851441524325634000919138625005754958661395943498472568671008574032⟩
def b386 : Box := ⟨-4451706574915339591117724848827079796561138204939300060994987686543882349911391238002032,-4451706574915339591117724848827079796561138204939300060994987526177165613511490878152893⟩
def b387 : Box := ⟨1120745550015466224204655973942122482816912359048143790664437955872661414726737754503397,1120745550015466224204655973942122482816912359048143790664438003284636261940207411082362⟩
def b388 : Box := ⟨1594175528201841085774684170525181008278575528166947872971212615492799377999973894435681,1594175528201841085774684170525181008278575528166947872971212691832752212654812780494956⟩
def b389 : Box := ⟨-244462969232455819818394577177004377777883245326497022590569316039389385298963519915445,-244462969232455819818394577177004377777883245326497022590569301101975789752172553310340⟩
def b390 : Box := ⟨-246954041105891060087606388027434575577677761898999442122880302712667829892603923302700,-246954041105891060087606388027434575577677761898999442122880296998725414990416507147563⟩
def b391 : Box := ⟨-4698660616021230651205331236854514372138815966838299503117867989256550179803995161304732,-4698660616021230651205331236854514372138815966838299503117867823175891028501907385300456⟩
def b392 : Box := ⟨343966962116902422845627673974312310899961252337333440608148175954334767570278971891878,343966962116902422845627673974312310899961252337333440608148184387882435067634350290491⟩
def b393 : Box := ⟨1938142490318743508620311844499493319178536780504281313579360791447134145570252866327559,1938142490318743508620311844499493319178536780504281313579360876220634647722447130785447⟩
def b394 : Box := ⟨-199076909547038624773505972278988339676939399625707714864021607290938804789000081005172,-199076909547038624773505972278988339676939399625707714864021598869197198967275030926607⟩
def b395 : Box := ⟨-443539878779494444591900549455992717454822644952204737454590923330328190087963600920617,-443539878779494444591900549455992717454822644952204737454590899971172988719447584236947⟩
def b396 : Box := ⟨43423712378620189671091028173130763133371812393561338151692508494830555498969986835769,43423712378620189671091028173130763133371812393561338151692511148148371649347309104800⟩
def b397 : Box := ⟨17086589793745267366324927023911318757466226660628582637344716774519847482751059437958,17086589793745267366324927023911318757466226660628582637344717818561239471223722917500⟩
def b398 : Box := ⟨-17086589793745267366324927023911318757466226660628582637344717818561239471223722917500,-17086589793745267366324927023911318757466226660628582637344716774519847482751059437958⟩
def b399 : Box := ⟨6755421318255896402408095428288098378189622989480300338756413337331047763840394280012254,6755421318255896402408095428288098378189622989480300338756413532498388798846255417977761⟩
def b400 : Box := ⟨-172411146602902181568772605271577450717044114027978456834745924632629090514505011701162,-172411146602902181568772605271577450717044114027978456834745914097795887037068011803293⟩
def b401 : Box := ⟨172411146602902181568772605271577450717044114027978456834745914097795887037068011803293,172411146602902181568772605271577450717044114027978456834745924632629090514505011701162⟩
def b402 : Box := ⟨-4526249469418328469636558631582936921421771852810321046283122075158754292766927149501439,-4526249469418328469636558631582936921421771852810321046283121898543261937987402373599294⟩
def b403 : Box := ⟨315619985457583241046685464388705683641108779412536054871183106413425308848824093288173,315619985457583241046685464388705683641108779412536054871183125698743967143070246275073⟩
def b404 : Box := ⟨-315619985457583241046685464388705683641108779412536054871183125698743967143070246275073,-315619985457583241046685464388705683641108779412536054871183106413425308848824093288173⟩
def b405 : Box := ⟨1622522504861160267573626380110787635537428001091745258708177665748390178427182620052486,1622522504861160267573626380110787635537428001091745258708177769807209338873623037497274⟩
def b406 : Box := ⟨-203719141027046516515328814314170314814902704438747518825474430032824487749136266596211,-203719141027046516515328814314170314814902704438747518825474417584979824793477127758606⟩
def b407 : Box := ⟨203719141027046516515328814314170314814902704438747518825474417584979824793477127758606,203719141027046516515328814314170314814902704438747518825474430032824487749136266596211⟩
def b408 : Box := ⟨-239820737752447928076571735141822402639919940513457218629116505745348365294486473162011,-239820737752447928076571735141822402639919940513457218629116469938348500970311317640736⟩
def b409 : Box := ⟨-94365920036513565573119156601371791767929845795284059913201740145821019419574342231915,-94365920036513565573119156601371791767929845795284059913201726056295161006420830372702⟩
def b410 : Box := ⟨94365920036513565573119156601371791767929845795284059913201726056295161006420830372702,94365920036513565573119156601371791767929845795284059913201740145821019419574342231915⟩
def b411 : Box := ⟨-5564467605939920035102098045096603667468519798175805930105237145846725608747655415924379,-5564467605939920035102098045096603667468519798175805930105236992549308927636898544896328⟩
def b412 : Box := ⟨952193308912279225172636945219319936547403199191928703014270474672161876928951168292479,952193308912279225172636945219319936547403199191928703014270616841625629605773168393203⟩
def b413 : Box := ⟨-952193308912279225172636945219319936547403199191928703014270616841625629605773168393203,-952193308912279225172636945219319936547403199191928703014270474672161876928951168292479⟩
def b414 : Box := ⟨5803228009343617177235458483068778441642219790288371635742142720489422134234621111619051,5803228009343617177235458483068778441642219790288371635742143057826226921917304249685282⟩
def b415 : Box := ⟨-1743107938397312532162290603041024884412950164555173023436794929024976640859307308837448,-1743107938397312532162290603041024884412950164555173023436794668766142068659133629869635⟩
def b416 : Box := ⟨1743107938397312532162290603041024884412950164555173023436794668766142068659133629869635,1743107938397312532162290603041024884412950164555173023436794929024976640859307308837448⟩
def b417 : Box := ⟨-2783141531021015937474268028541912037008821688255148022846327406392612224107793519631804,-2783141531021015937474268028541912037008821688255148022846326969518285297128095064761846⟩
def b418 : Box := ⟨1125101287273994800639344549564899142273396751671985598964842390088623853706914609590594,1125101287273994800639344549564899142273396751671985598964842558074520395967594955838171⟩
def b419 : Box := ⟨-1125101287273994800639344549564899142273396751671985598964842558074520395967594955838171,-1125101287273994800639344549564899142273396751671985598964842390088623853706914609590594⟩
def b420 : Box := ⟨497421217587165466934281830545888493264031249419759659743335107673869782459587664214315,497421217587165466934281830545888493264031249419759659743335379718585485166708427906680⟩
def b421 : Box := ⟨195727906115227284545223867477948963070249127600036254102949557288961008806953035085803,195727906115227284545223867477948963070249127600036254102949664334540673658150395243017⟩
def b422 : Box := ⟨-195727906115227284545223867477948963070249127600036254102949664334540673658150395243017,-195727906115227284545223867477948963070249127600036254102949557288961008806953035085803⟩
def b423 : Box := ⟨2171341151159986422664569828511286468739721777345761152277988206680792272541567380352873,2171341151159986422664569828511286468739721777345761152277988369055506726906029031457390⟩
def b424 : Box := ⟨-1974979976862585972644221324814560071905848179699017956608204764039877098141046647941616,-1974979976862585972644221324814560071905848179699017956608203683903269877541349088333585⟩
def b425 : Box := ⟨1974979976862585972644221324814560071905848179699017956608203683903269877541349088333585,1974979976862585972644221324814560071905848179699017956608204764039877098141046647941616⟩
def b426 : Box := ⟨-3589487629077334062457876720282043595562671618476787973497033461943455731206306327590794,-3589487629077334062457876720282043595562671618476787973497032228509431829495851896954712⟩
def b427 : Box := ⟨3615445775162513712270016718810374555978666048703002843478818637210848217011212676264990,3615445775162513712270016718810374555978666048703002843478820614534861080003926477687668⟩
def b428 : Box := ⟨-3615445775162513712270016718810374555978666048703002843478820614534861080003926477687668,-3615445775162513712270016718810374555978666048703002843478818637210848217011212676264990⟩
def b429 : Box := ⟨2187782234181103464965441764258403885663553741585368792263322105954561054230694633931383,2187782234181103464965441764258403885663553741585368792263324420615378704906091573420292⟩
def b430 : Box := ⟨-2333614922002320491105301092019651940407098246023780800716900894548110140687738652895750,-2333614922002320491105301092019651940407098246023780800716899618270409130736404287231523⟩
def b431 : Box := ⟨2333614922002320491105301092019651940407098246023780800716899618270409130736404287231523,2333614922002320491105301092019651940407098246023780800716900894548110140687738652895750⟩
def b432 : Box := ⟨-449526609018695446368966936522260096601723442231367222129427788122203093371389232400281,-449526609018695446368966936522260096601723442231367222129426074970175156440356411866096⟩
def b433 : Box := ⟨-176882084670804569278229803189573988367199885479122915742956427429252400595721927885076,-176882084670804569278229803189573988367199885479122915742955753329219210108416291191553⟩
def b434 : Box := ⟨176882084670804569278229803189573988367199885479122915742955753329219210108416291191553,176882084670804569278229803189573988367199885479122915742956427429252400595721927885076⟩
def b435 : Box := ⟨-114636224138849585754312043766201780711862077403683964705469353196738220895559497918532,-114636224138849585754312043766201780711862077403683964705468672351649059763241601883336⟩
def b436 : Box := ⟨1784817415279004297993599762819591343180992748022026535631477801402026859738487268884041,1784817415279004297993599762819591343180992748022026535631484603365499405204288906900054⟩
def b437 : Box := ⟨-1784817415279004297993599762819591343180992748022026535631484603365499405204288906900054,-1784817415279004297993599762819591343180992748022026535631477801402026859738487268884041⟩
def b438 : Box := ⟨386523735880982124670970065691695125558729029323734616646503603315292867337278473452819,386523735880982124670970065691695125558729029323734616646510567653479867167541762573349⟩
def b439 : Box := ⟨-3267329623137708783709435769152661330908231821823817468283428188570572726202120292793168,-3267329623137708783709435769152661330908231821823817468283415736732889444609922524589348⟩
def b440 : Box := ⟨3267329623137708783709435769152661330908231821823817468283415736732889444609922524589348,3267329623137708783709435769152661330908231821823817468283428188570572726202120292793168⟩
def b441 : Box := ⟨-322158005939625278748440951129382264654439796652970505213617725210566286596383803001446,-322158005939625278748440951129382264654439796652970505213604039938859103293731604161544⟩
def b442 : Box := ⟨2108920901548204501363032746044904072696162401512281070524319763630256951420207958762956,2108920901548204501363032746044904072696162401512281070524327800756528814964942546178471⟩
def b443 : Box := ⟨-2108920901548204501363032746044904072696162401512281070524327800756528814964942546178471,-2108920901548204501363032746044904072696162401512281070524319763630256951420207958762956⟩
def b444 : Box := ⟨78861332632898963602409018213499812967391340073087721738994305198032239265752087752912,78861332632898963602409018213499812967391340073087721739004656985121753485883614657336⟩
def b445 : Box := ⟨31030770228431091188997630083388736939611218872784500914540780254975316133319552945175,31030770228431091188997630083388736939611218872784500914544853530380433354678480274775⟩
def b446 : Box := ⟨-31030770228431091188997630083388736939611218872784500914544853530380433354678480274775,-31030770228431091188997630083388736939611218872784500914540780254975316133319552945175⟩
def b447 : Box := ⟨-313114011610055138497228783463084811505614534633472659020174415367257992213460036575824,-313114011610055138497228783463084811505614534633472659020133314241082262456073892962172⟩
def b448 : Box := ⟨313114011610055138497228783463084811505614534633472659020133314241082262456073892962172,313114011610055138497228783463084811505614534633472659020174415367257992213460036575824⟩
def b449 : Box := ⟨198477787471205552742916739696883030793752457229788694314663961044344041560514395043640,198477787471205552742916739696883030793752457229788694314705743015608932450218434692488⟩
def b450 : Box := ⟨573194029145605367516359404947640675474820631163868167077673858430312024508295972396142,573194029145605367516359404947640675474820631163868167077749099138940637945862516998641⟩
def b451 : Box := ⟨-573194029145605367516359404947640675474820631163868167077749099138940637945862516998641,-573194029145605367516359404947640675474820631163868167077673858430312024508295972396142⟩
def b452 : Box := ⟨-186670293264623242845389339255945549916091601840133550431245495823647770608584043545822,-186670293264623242845389339255945549916091601840133550431163290776832157340754209822793⟩
def b453 : Box := ⟨-369972120396880283810537269781444413876208655476267730711124194287184832572964575354928,-369972120396880283810537269781444413876208655476267730711075629642237317451293720132057⟩
def b454 : Box := ⟨369972120396880283810537269781444413876208655476267730711075629642237317451293720132057,369972120396880283810537269781444413876208655476267730711124194287184832572964575354928⟩
def b455 : Box := ⟨47814114457255005062096318652062149221768858823297225497457904431671030854909917130611,47814114457255005062096318652062149221768858823297225497520154348325729279232971193384⟩
def b456 : Box := ⟨18814148199925539380214012538459102405112816972692714370712041532714754791375323673030,18814148199925539380214012538459102405112816972692714370736535955975934778604987023409⟩
def b457 : Box := ⟨-18814148199925539380214012538459102405112816972692714370736535955975934778604987023409,-18814148199925539380214012538459102405112816972692714370712041532714754791375323673030⟩
def b458 : Box := ⟨-189842964726261956616475212153011453470602658042906692706523022131605324751050642037751,-189842964726261956616475212153011453470602658042906692706275862712972663720691953867424⟩
def b459 : Box := ⟨189842964726261956616475212153011453470602658042906692706275862712972663720691953867424,189842964726261956616475212153011453470602658042906692706523022131605324751050642037751⟩
def b460 : Box := ⟨158812194497830865427477582069622716530991439170122191791731009182592230366013473592649,158812194497830865427477582069622716530991439170122191791982241876630008617731089092576⟩
def b461 : Box := ⟨347531090342616447849487821300003143223985274505764738910432570273571323100734476224624,347531090342616447849487821300003143223985274505764738910885026240900480069170948249124⟩
def b462 : Box := ⟨-347531090342616447849487821300003143223985274505764738910885026240900480069170948249124,-347531090342616447849487821300003143223985274505764738910432570273571323100734476224624⟩
def b463 : Box := ⟨-149053302871410895106571081603120112430232817275976044596221065196556438508656553205484,-149053302871410895106571081603120112430232817275976044595726827257962390650516041532136⟩
def b464 : Box := ⟨-224316388273535035675322940337512941380264292258847986072618694413596819375958264428167,-224316388273535035675322940337512941380264292258847986072326653524984445026327763160841⟩
def b465 : Box := ⟨224316388273535035675322940337512941380264292258847986072326653524984445026327763160841,224316388273535035675322940337512941380264292258847986072618694413596819375958264428167⟩
def b466 : Box := ⟨37646095008911792829933601081567391464172690418714435641081157701336674417743719615019,37646095008911792829933601081567391464172690418714435641455403636764662035204054605374⟩
def b467 : Box := ⟨29883077320730613843213645658453456800074250312659627641155386716719186400018870091885,29883077320730613843213645658453456800074250312659627641455778192306727807354378870618⟩
def b468 : Box := ⟨-119170225550680281263357435944666655630158566963316416955065678479837252108637683113599,-119170225550680281263357435944666655630158566963316416954271049065655662843161662661518⟩
def b469 : Box := ⟨-94596081309810889042326659427996122344154777611908348098562879274818290309613026135340,-94596081309810889042326659427996122344154777611908348097921604444553498648551986275526⟩
def b470 : Box := ⟨64216113188019976385150922641626594186836661558213843693168129907773940056400447457309,64216113188019976385150922641626594186836661558213843694060637432076509969179102817050⟩
def b471 : Box := ⟨50974080450578456772280291883030882844827545314350326542475227076645681730061266301990,50974080450578456772280291883030882844827545314350326543189351660561784880895576472280⟩
def b472 : Box := ⟨32159932250652917392066279344571780439714728341657612171738691120669746951456279278581,32159932250652917392066279344571780439714728341657612172477310127847030089520252799250⟩
def b473 : Box := ⟨106876392391195645276557715777908387936871758206169428215402707704810732678188688950409,106876392391195645276557715777908387936871758206169428215850943463939382201486094274924⟩
def b474 : Box := ⟨-318011088762625273762500421377715242976043242968987334526991535118856805560185417042730,-318011088762625273762500421377715242976043242968987334525817343980547356336834144046821⟩
def b475 : Box := ⟨-252433883304327288514587915748475094625863638543144562135287905127963732267604993949986,-252433883304327288514587915748475094625863638543144562134327807939064858164885179614846⟩
def b476 : Box := ⟨49314555861493215662847948348512241039565877673925779178899078334937981807237295501695,49314555861493215662847948348512241039565877673925779180228181920761815219910673737577⟩
def b477 : Box := ⟨39145379766417615340057753623027471527565559597840139531416154865027380375341113502612,39145379766417615340057753623027471527565559597840139532475531093765165694199344961847⟩
def b478 : Box := ⟨65654779379877197530703942437023868316942750475829824276952007648798651369370083053170,65654779379877197530703942437023868316942750475829824278047359149158519876946030671201⟩
def b479 : Box := ⟨152311836159561309755533758947202373576040642706053926092826383310793607371251604000750,152311836159561309755533758947202373576040642706053926095367477802858504868526878498485⟩
def b480 : Box := ⟨48983383318640389583053569452307270522958705358500870610072152845863293406038773707504,48983383318640389583053569452307270522958705358500870612014371284991679199541023377280⟩
def b481 : Box := ⟨12985200828131080899100122578364990454846727717324141796164497860608755652937936128593,12985200828131080899100122578364990454846727717324141796696990213202163753661828215000⟩
def b482 : Box := ⟨147806594614608264772518263765670092451531846918443913366076673289406031372397599433720,147806594614608264772518263765670092451531846918443913372118038932542753580315006521877⟩
def b483 : Box := ⟨-208124263566492045145180056728386556463839167344537162338640805955051377676206928836301,-208124263566492045145180056728386556463839167344537162330032965444427302241458954440511⟩
def b484 : Box := ⟨65951576307035474608937644402681011695373645698440814868439713137178803730954039323934,65951576307035474608937644402681011695373645698440814871324003530794807822193594684170⟩
def b485 : Box := ⟨-12985200828131080899100122578364990454846727717324141796696990213202163753661828215000,-12985200828131080899100122578364990454846727717324141796164497860608755652937936128593⟩
def b486 : Box := ⟨-147806594614608264772518263765670092451531846918443913372118038932542753580315006521877,-147806594614608264772518263765670092451531846918443913366076673289406031372397599433720⟩
def b487 : Box := ⟨208124263566492045145180056728386556463839167344537162330032965444427302241458954440511,208124263566492045145180056728386556463839167344537162338640805955051377676206928836301⟩
def b488 : Box := ⟨-65951576307035474608937644402681011695373645698440814871324003530794807822193594684170,-65951576307035474608937644402681011695373645698440814868439713137178803730954039323934⟩
def b489 : Box := ⟨-31799349028056620279314135116824092859959544690016856167433526169178098532266815238409,-31799349028056620279314135116824092859959544690016856166876539393323510444313259801623⟩
def b490 : Box := ⟨11005599883222600654959318303952624079459592251678278419612970250049476785698467070772,11005599883222600654959318303952624079459592251678278425905568587223977245333489658856⟩
def b491 : Box := ⟨59070960695081150038608975125266444033606350068561117733811900247870863732802401235027,59070960695081150038608975125266444033606350068561117742913978697088987025690887304165⟩
def b492 : Box := ⟨-28305481298123681779004043321113620231200955279726379230242845829458133404449875069151,-28305481298123681779004043321113620231200955279726379226984309500414141695749984718560⟩
def b493 : Box := ⟨20024472372448676357156974360337604713067696235247435715554205032403542250782158815367,20024472372448676357156974360337604713067696235247435717904438199813170028894818861250⟩
def b494 : Box := ⟨79095433067529826395765949485604048746674046303808553449366105280274405983584560050394,79095433067529826395765949485604048746674046303808553460818416896902157054585706165415⟩
def b495 : Box := ⟨-55955392440283451111044962654108395902542406629931207195227255454882829132477176676330,-55955392440283451111044962654108395902542406629931207186999643063192717469585692010479⟩
def b496 : Box := ⟨-44949792557060850456085644350155771823082814378252928775614285204833352346778709605558,-44949792557060850456085644350155771823082814378252928761094074475968740224252202351623⟩
def b497 : Box := ⟨31799349028056620279314135116644485223658999446494282632921902479633837437828805326372,31799349028056620279314135116644485223658999446494282643265578136885597365376211204069⟩
def b498 : Box := ⟨-179607636300545243522573534511623689544261094438009912037,-179607636300545243522573523610961256437913078937048597554⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c3 {x : Inputs} (h : Domain x) : b3.covers (v3 x) := h.r
private theorem c4 {x : Inputs} : b4.covers (v4 x) :=
  const_exact (b:=b4) (n:=42) (d:=1) (by decide +kernel)
private theorem c5 {x : Inputs} (h : Domain x) : b5.covers (v5 x) :=
  mul_sound (c:=b5) (c0 (x:=x) h) (c4 (x:=x)) (by decide +kernel)
private theorem c6 {x : Inputs} : b6.covers (v6 x) :=
  const_exact (b:=b6) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c7 {x : Inputs} (h : Domain x) : b7.covers (v7 x) :=
  add_exact (c:=b7) (c5 (x:=x) h) (c6 (x:=x)) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  mul_sound (c:=b8) (c0 (x:=x) h) (c7 (x:=x) h) (by decide +kernel)
private theorem c9 {x : Inputs} : b9.covers (v9 x) :=
  const_exact (b:=b9) (n:=56) (d:=1) (by decide +kernel)
private theorem c10 {x : Inputs} (h : Domain x) : b10.covers (v10 x) :=
  add_exact (c:=b10) (c8 (x:=x) h) (c9 (x:=x)) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  mul_sound (c:=b11) (c0 (x:=x) h) (c10 (x:=x) h) (by decide +kernel)
private theorem c12 {x : Inputs} : b12.covers (v12 x) :=
  const_exact (b:=b12) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c13 {x : Inputs} (h : Domain x) : b13.covers (v13 x) :=
  add_exact (c:=b13) (c11 (x:=x) h) (c12 (x:=x)) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  mul_sound (c:=b14) (c0 (x:=x) h) (c13 (x:=x) h) (by decide +kernel)
private theorem c15 {x : Inputs} : b15.covers (v15 x) :=
  const_exact (b:=b15) (n:=1) (d:=1) (by decide +kernel)
private theorem c16 {x : Inputs} (h : Domain x) : b16.covers (v16 x) :=
  add_exact (c:=b16) (c14 (x:=x) h) (c15 (x:=x)) (by decide +kernel)
private theorem c17 {x : Inputs} : b17.covers (v17 x) :=
  const_exact (b:=b17) (n:=132) (d:=1) (by decide +kernel)
private theorem c18 {x : Inputs} (h : Domain x) : b18.covers (v18 x) :=
  mul_sound (c:=b18) (c0 (x:=x) h) (c17 (x:=x)) (by decide +kernel)
private theorem c19 {x : Inputs} : b19.covers (v19 x) :=
  const_exact (b:=b19) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c20 {x : Inputs} (h : Domain x) : b20.covers (v20 x) :=
  add_exact (c:=b20) (c18 (x:=x) h) (c19 (x:=x)) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  mul_sound (c:=b21) (c0 (x:=x) h) (c20 (x:=x) h) (by decide +kernel)
private theorem c22 {x : Inputs} : b22.covers (v22 x) :=
  const_exact (b:=b22) (n:=300) (d:=1) (by decide +kernel)
private theorem c23 {x : Inputs} (h : Domain x) : b23.covers (v23 x) :=
  add_exact (c:=b23) (c21 (x:=x) h) (c22 (x:=x)) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  mul_sound (c:=b24) (c0 (x:=x) h) (c23 (x:=x) h) (by decide +kernel)
private theorem c25 {x : Inputs} : b25.covers (v25 x) :=
  const_exact (b:=b25) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c26 {x : Inputs} (h : Domain x) : b26.covers (v26 x) :=
  add_exact (c:=b26) (c24 (x:=x) h) (c25 (x:=x)) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  mul_sound (c:=b27) (c0 (x:=x) h) (c26 (x:=x) h) (by decide +kernel)
private theorem c28 {x : Inputs} : b28.covers (v28 x) :=
  const_exact (b:=b28) (n:=20) (d:=1) (by decide +kernel)
private theorem c29 {x : Inputs} (h : Domain x) : b29.covers (v29 x) :=
  add_exact (c:=b29) (c27 (x:=x) h) (c28 (x:=x)) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  mul_sound (c:=b30) (c0 (x:=x) h) (c29 (x:=x) h) (by decide +kernel)
private theorem c31 {x : Inputs} : b31.covers (v31 x) :=
  const_exact (b:=b31) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c32 {x : Inputs} (h : Domain x) : b32.covers (v32 x) :=
  add_exact (c:=b32) (c30 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  mul_sound (c:=b33) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c34 {x : Inputs} (h : Domain x) : b34.covers (v34 x) :=
  mul_sound (c:=b34) (c16 (x:=x) h) (c25 (x:=x)) (by decide +kernel)
private theorem c35 {x : Inputs} (h : Domain x) : b35.covers (v35 x) :=
  mul_sound (c:=b35) (c9 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c36 {x : Inputs} (h : Domain x) : b36.covers (v36 x) :=
  neg_exact (c:=b36) (c35 (x:=x) h) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  add_exact (c:=b37) (c34 (x:=x) h) (c36 (x:=x) h) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c33 (x:=x) h) (c37 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  mul_sound (c:=b39) (c0 (x:=x) h) (c33 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  mul_sound (c:=b40) (c16 (x:=x) h) (c22 (x:=x)) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c6 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  neg_exact (c:=b42) (c41 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  add_exact (c:=b43) (c40 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c39 (x:=x) h) (c43 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  mul_sound (c:=b45) (c33 (x:=x) h) (c33 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  mul_sound (c:=b46) (c16 (x:=x) h) (c19 (x:=x)) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c4 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  neg_exact (c:=b48) (c47 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  add_exact (c:=b49) (c46 (x:=x) h) (c48 (x:=x) h) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c45 (x:=x) h) (c49 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  mul_sound (c:=b51) (c0 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  mul_sound (c:=b52) (c16 (x:=x) h) (c17 (x:=x)) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c51 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  add_exact (c:=b54) (c50 (x:=x) h) (c53 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  add_exact (c:=b55) (c44 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  add_exact (c:=b56) (c38 (x:=x) h) (c55 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  inv_exact (c:=b57) (c53 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  mul_sound (c:=b58) (c56 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c54 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  add_exact (c:=b61) (c1 (x:=x) h) (c60 (x:=x) h) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c1 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  mul_sound (c:=b64) (c1 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c58 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} : b66.covers (v66 x) :=
  const_exact (b:=b66) (n:=6) (d:=1) (by decide +kernel)
private theorem c67 {x : Inputs} : b67.covers (v67 x) :=
  const_exact (b:=b67) (n:=2) (d:=1) (by decide +kernel)
private theorem c68 {x : Inputs} : b68.covers (v68 x) :=
  const_exact (b:=b68) (n:=1) (d:=2) (by decide +kernel)
private theorem c69 {x : Inputs} : b69.covers (v69 x) :=
  const_exact (b:=b69) (n:=3) (d:=1) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  neg_exact (c:=b71) (c2 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  add_exact (c:=b72) (c61 (x:=x) h) (c71 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  mul_sound (c:=b73) (c70 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  add_exact (c:=b74) (c2 (x:=x) h) (c66 (x:=x)) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  mul_sound (c:=b75) (c65 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  neg_exact (c:=b76) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c73 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c78 {x : Inputs} : b78.covers (v78 x) :=
  const_exact (b:=b78) (n:=12) (d:=1) (by decide +kernel)
private theorem c79 {x : Inputs} (h : Domain x) : b79.covers (v79 x) :=
  mul_sound (c:=b79) (c77 (x:=x) h) (c78 (x:=x)) (by decide +kernel)
private theorem c80 {x : Inputs} (h : Domain x) : b80.covers (v80 x) :=
  mul_sound (c:=b80) (c2 (x:=x) h) (c70 (x:=x) h) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  inv_exact (c:=b81) (c79 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} (h : Domain x) : b82.covers (v82 x) :=
  mul_sound (c:=b82) (c80 (x:=x) h) (c81 (x:=x) h) (by decide +kernel)
private theorem c83 {x : Inputs} : b83.covers (v83 x) :=
  const_exact (b:=b83) (n:=1) (d:=4) (by decide +kernel)
private theorem c84 {x : Inputs} (h : Domain x) : b84.covers (v84 x) :=
  neg_exact (c:=b84) (c82 (x:=x) h) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  add_exact (c:=b85) (c83 (x:=x)) (c84 (x:=x) h) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  mul_sound (c:=b86) (c2 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  mul_sound (c:=b87) (c65 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c88 {x : Inputs} (h : Domain x) : b88.covers (v88 x) :=
  mul_sound (c:=b88) (c81 (x:=x) h) (c87 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} (h : Domain x) : b89.covers (v89 x) :=
  neg_exact (c:=b89) (c88 (x:=x) h) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  inv_exact (c:=b90) (c74 (x:=x) h) (by decide +kernel)
private theorem c91 {x : Inputs} (h : Domain x) : b91.covers (v91 x) :=
  mul_sound (c:=b91) (c70 (x:=x) h) (c90 (x:=x) h) (by decide +kernel)
private theorem c92 {x : Inputs} : b92.covers (v92 x) :=
  const_exact (b:=b92) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  mul_sound (c:=b93) (c2 (x:=x) h) (c92 (x:=x)) (by decide +kernel)
private theorem c94 {x : Inputs} : b94.covers (v94 x) :=
  const_exact (b:=b94) (n:=8) (d:=1) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  mul_sound (c:=b95) (c2 (x:=x) h) (c94 (x:=x)) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c66 (x:=x)) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c85 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c89 (x:=x) h) (c96 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  add_exact (c:=b99) (c97 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  mul_sound (c:=b100) (c85 (x:=x) h) (c96 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c31 (x:=x)) (c71 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  mul_sound (c:=b102) (c2 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  add_exact (c:=b103) (c99 (x:=x) h) (c101 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  add_exact (c:=b104) (c100 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  mul_sound (c:=b105) (c2 (x:=x) h) (c67 (x:=x)) (by decide +kernel)
private theorem c106 {x : Inputs} (h : Domain x) : b106.covers (v106 x) :=
  add_exact (c:=b106) (c69 (x:=x)) (c105 (x:=x) h) (by decide +kernel)
private theorem c107 {x : Inputs} : b107.covers (v107 x) :=
  const_exact (b:=b107) (n:=10) (d:=1) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c106 (x:=x) h) (c107 (x:=x)) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c108 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c103 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} (h : Domain x) : b111.covers (v111 x) :=
  mul_sound (c:=b111) (c104 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  add_exact (c:=b112) (c3 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  mul_sound (c:=b113) (c3 (x:=x) h) (c85 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  add_exact (c:=b114) (c89 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  inv_exact (c:=b115) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c112 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  add_exact (c:=b117) (c15 (x:=x)) (c116 (x:=x) h) (by decide +kernel)
private theorem c118 {x : Inputs} (h : Domain x) : b118.covers (v118 x) :=
  mul_sound (c:=b118) (c31 (x:=x)) (c85 (x:=x) h) (by decide +kernel)
private theorem c119 {x : Inputs} (h : Domain x) : b119.covers (v119 x) :=
  add_exact (c:=b119) (c89 (x:=x) h) (c118 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} (h : Domain x) : b120.covers (v120 x) :=
  mul_sound (c:=b120) (c110 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c111 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c122 {x : Inputs} (h : Domain x) : b122.covers (v122 x) :=
  mul_sound (c:=b122) (c31 (x:=x)) (c120 (x:=x) h) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c31 (x:=x)) (c121 (x:=x) h) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c119 (x:=x) h) (c122 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  add_exact (c:=b125) (c85 (x:=x) h) (c123 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  neg_exact (c:=b126) (c124 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  inv_exact (c:=b127) (c125 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  mul_sound (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  neg_exact (c:=b129) (c3 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  add_exact (c:=b130) (c128 (x:=x) h) (c129 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  add_exact (c:=b131) (c85 (x:=x) h) (c89 (x:=x) h) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  inv_exact (c:=b132) (c131 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  mul_sound (c:=b133) (c82 (x:=x) h) (c132 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c65 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  mul_sound (c:=b135) (c63 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} (h : Domain x) : b136.covers (v136 x) :=
  mul_sound (c:=b136) (c61 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  add_exact (c:=b137) (c91 (x:=x) h) (c135 (x:=x) h) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  add_exact (c:=b138) (c2 (x:=x) h) (c136 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  add_exact (c:=b139) (c15 (x:=x)) (c133 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c0 (x:=x) h) (c12 (x:=x)) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c9 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  mul_sound (c:=b142) (c6 (x:=x)) (c39 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  mul_sound (c:=b143) (c4 (x:=x)) (c45 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c31 (x:=x)) (c65 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c31 (x:=x)) (c63 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c31 (x:=x)) (c61 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c65 (x:=x) h) (c145 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  add_exact (c:=b148) (c63 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  add_exact (c:=b149) (c31 (x:=x)) (c61 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  mul_sound (c:=b150) (c139 (x:=x) h) (c144 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  neg_exact (c:=b151) (c150 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c139 (x:=x) h) (c147 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  neg_exact (c:=b153) (c152 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c134 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c139 (x:=x) h) (c148 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  neg_exact (c:=b156) (c155 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  add_exact (c:=b157) (c137 (x:=x) h) (c156 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c139 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  neg_exact (c:=b159) (c158 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c138 (x:=x) h) (c159 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c144 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  neg_exact (c:=b162) (c161 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c147 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  neg_exact (c:=b164) (c163 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c151 (x:=x) h) (c164 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  mul_sound (c:=b166) (c148 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  neg_exact (c:=b167) (c166 (x:=x) h) (by decide +kernel)
private theorem c168 {x : Inputs} (h : Domain x) : b168.covers (v168 x) :=
  add_exact (c:=b168) (c154 (x:=x) h) (c167 (x:=x) h) (by decide +kernel)
private theorem c169 {x : Inputs} (h : Domain x) : b169.covers (v169 x) :=
  mul_sound (c:=b169) (c149 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c170 {x : Inputs} (h : Domain x) : b170.covers (v170 x) :=
  neg_exact (c:=b170) (c169 (x:=x) h) (by decide +kernel)
private theorem c171 {x : Inputs} (h : Domain x) : b171.covers (v171 x) :=
  add_exact (c:=b171) (c157 (x:=x) h) (c170 (x:=x) h) (by decide +kernel)
private theorem c172 {x : Inputs} (h : Domain x) : b172.covers (v172 x) :=
  mul_sound (c:=b172) (c144 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c173 {x : Inputs} (h : Domain x) : b173.covers (v173 x) :=
  neg_exact (c:=b173) (c172 (x:=x) h) (by decide +kernel)
private theorem c174 {x : Inputs} (h : Domain x) : b174.covers (v174 x) :=
  mul_sound (c:=b174) (c147 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c175 {x : Inputs} (h : Domain x) : b175.covers (v175 x) :=
  neg_exact (c:=b175) (c174 (x:=x) h) (by decide +kernel)
private theorem c176 {x : Inputs} (h : Domain x) : b176.covers (v176 x) :=
  add_exact (c:=b176) (c162 (x:=x) h) (c175 (x:=x) h) (by decide +kernel)
private theorem c177 {x : Inputs} (h : Domain x) : b177.covers (v177 x) :=
  mul_sound (c:=b177) (c148 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c178 {x : Inputs} (h : Domain x) : b178.covers (v178 x) :=
  neg_exact (c:=b178) (c177 (x:=x) h) (by decide +kernel)
private theorem c179 {x : Inputs} (h : Domain x) : b179.covers (v179 x) :=
  add_exact (c:=b179) (c165 (x:=x) h) (c178 (x:=x) h) (by decide +kernel)
private theorem c180 {x : Inputs} (h : Domain x) : b180.covers (v180 x) :=
  mul_sound (c:=b180) (c149 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c181 {x : Inputs} (h : Domain x) : b181.covers (v181 x) :=
  neg_exact (c:=b181) (c180 (x:=x) h) (by decide +kernel)
private theorem c182 {x : Inputs} (h : Domain x) : b182.covers (v182 x) :=
  add_exact (c:=b182) (c168 (x:=x) h) (c181 (x:=x) h) (by decide +kernel)
private theorem c183 {x : Inputs} (h : Domain x) : b183.covers (v183 x) :=
  inv_exact (c:=b183) (c138 (x:=x) h) (by decide +kernel)
private theorem c184 {x : Inputs} (h : Domain x) : b184.covers (v184 x) :=
  mul_sound (c:=b184) (c157 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c185 {x : Inputs} (h : Domain x) : b185.covers (v185 x) :=
  mul_sound (c:=b185) (c168 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c186 {x : Inputs} (h : Domain x) : b186.covers (v186 x) :=
  mul_sound (c:=b186) (c179 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c187 {x : Inputs} (h : Domain x) : b187.covers (v187 x) :=
  mul_sound (c:=b187) (c137 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c188 {x : Inputs} (h : Domain x) : b188.covers (v188 x) :=
  neg_exact (c:=b188) (c187 (x:=x) h) (by decide +kernel)
private theorem c189 {x : Inputs} (h : Domain x) : b189.covers (v189 x) :=
  add_exact (c:=b189) (c154 (x:=x) h) (c188 (x:=x) h) (by decide +kernel)
private theorem c190 {x : Inputs} (h : Domain x) : b190.covers (v190 x) :=
  mul_sound (c:=b190) (c137 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c191 {x : Inputs} (h : Domain x) : b191.covers (v191 x) :=
  neg_exact (c:=b191) (c190 (x:=x) h) (by decide +kernel)
private theorem c192 {x : Inputs} (h : Domain x) : b192.covers (v192 x) :=
  add_exact (c:=b192) (c165 (x:=x) h) (c191 (x:=x) h) (by decide +kernel)
private theorem c193 {x : Inputs} (h : Domain x) : b193.covers (v193 x) :=
  mul_sound (c:=b193) (c137 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c194 {x : Inputs} (h : Domain x) : b194.covers (v194 x) :=
  neg_exact (c:=b194) (c193 (x:=x) h) (by decide +kernel)
private theorem c195 {x : Inputs} (h : Domain x) : b195.covers (v195 x) :=
  add_exact (c:=b195) (c176 (x:=x) h) (c194 (x:=x) h) (by decide +kernel)
private theorem c196 {x : Inputs} (h : Domain x) : b196.covers (v196 x) :=
  mul_sound (c:=b196) (c134 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c197 {x : Inputs} (h : Domain x) : b197.covers (v197 x) :=
  neg_exact (c:=b197) (c196 (x:=x) h) (by decide +kernel)
private theorem c198 {x : Inputs} (h : Domain x) : b198.covers (v198 x) :=
  add_exact (c:=b198) (c151 (x:=x) h) (c197 (x:=x) h) (by decide +kernel)
private theorem c199 {x : Inputs} (h : Domain x) : b199.covers (v199 x) :=
  mul_sound (c:=b199) (c134 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c200 {x : Inputs} (h : Domain x) : b200.covers (v200 x) :=
  neg_exact (c:=b200) (c199 (x:=x) h) (by decide +kernel)
private theorem c201 {x : Inputs} (h : Domain x) : b201.covers (v201 x) :=
  add_exact (c:=b201) (c162 (x:=x) h) (c200 (x:=x) h) (by decide +kernel)
private theorem c202 {x : Inputs} (h : Domain x) : b202.covers (v202 x) :=
  mul_sound (c:=b202) (c134 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c203 {x : Inputs} (h : Domain x) : b203.covers (v203 x) :=
  neg_exact (c:=b203) (c202 (x:=x) h) (by decide +kernel)
private theorem c204 {x : Inputs} (h : Domain x) : b204.covers (v204 x) :=
  add_exact (c:=b204) (c173 (x:=x) h) (c203 (x:=x) h) (by decide +kernel)
private theorem c205 {x : Inputs} (h : Domain x) : b205.covers (v205 x) :=
  mul_sound (c:=b205) (c139 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c206 {x : Inputs} (h : Domain x) : b206.covers (v206 x) :=
  neg_exact (c:=b206) (c205 (x:=x) h) (by decide +kernel)
private theorem c207 {x : Inputs} (h : Domain x) : b207.covers (v207 x) :=
  add_exact (c:=b207) (c160 (x:=x) h) (c206 (x:=x) h) (by decide +kernel)
private theorem c208 {x : Inputs} (h : Domain x) : b208.covers (v208 x) :=
  mul_sound (c:=b208) (c139 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c209 {x : Inputs} (h : Domain x) : b209.covers (v209 x) :=
  neg_exact (c:=b209) (c208 (x:=x) h) (by decide +kernel)
private theorem c210 {x : Inputs} (h : Domain x) : b210.covers (v210 x) :=
  add_exact (c:=b210) (c171 (x:=x) h) (c209 (x:=x) h) (by decide +kernel)
private theorem c211 {x : Inputs} (h : Domain x) : b211.covers (v211 x) :=
  mul_sound (c:=b211) (c139 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c212 {x : Inputs} (h : Domain x) : b212.covers (v212 x) :=
  neg_exact (c:=b212) (c211 (x:=x) h) (by decide +kernel)
private theorem c213 {x : Inputs} (h : Domain x) : b213.covers (v213 x) :=
  add_exact (c:=b213) (c182 (x:=x) h) (c212 (x:=x) h) (by decide +kernel)
private theorem c214 {x : Inputs} (h : Domain x) : b214.covers (v214 x) :=
  inv_exact (c:=b214) (c189 (x:=x) h) (by decide +kernel)
private theorem c215 {x : Inputs} (h : Domain x) : b215.covers (v215 x) :=
  mul_sound (c:=b215) (c192 (x:=x) h) (c214 (x:=x) h) (by decide +kernel)
private theorem c216 {x : Inputs} (h : Domain x) : b216.covers (v216 x) :=
  mul_sound (c:=b216) (c195 (x:=x) h) (c214 (x:=x) h) (by decide +kernel)
private theorem c217 {x : Inputs} (h : Domain x) : b217.covers (v217 x) :=
  mul_sound (c:=b217) (c184 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c218 {x : Inputs} (h : Domain x) : b218.covers (v218 x) :=
  neg_exact (c:=b218) (c217 (x:=x) h) (by decide +kernel)
private theorem c219 {x : Inputs} (h : Domain x) : b219.covers (v219 x) :=
  add_exact (c:=b219) (c185 (x:=x) h) (c218 (x:=x) h) (by decide +kernel)
private theorem c220 {x : Inputs} (h : Domain x) : b220.covers (v220 x) :=
  mul_sound (c:=b220) (c184 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c221 {x : Inputs} (h : Domain x) : b221.covers (v221 x) :=
  neg_exact (c:=b221) (c220 (x:=x) h) (by decide +kernel)
private theorem c222 {x : Inputs} (h : Domain x) : b222.covers (v222 x) :=
  add_exact (c:=b222) (c186 (x:=x) h) (c221 (x:=x) h) (by decide +kernel)
private theorem c223 {x : Inputs} (h : Domain x) : b223.covers (v223 x) :=
  mul_sound (c:=b223) (c198 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c224 {x : Inputs} (h : Domain x) : b224.covers (v224 x) :=
  neg_exact (c:=b224) (c223 (x:=x) h) (by decide +kernel)
private theorem c225 {x : Inputs} (h : Domain x) : b225.covers (v225 x) :=
  add_exact (c:=b225) (c201 (x:=x) h) (c224 (x:=x) h) (by decide +kernel)
private theorem c226 {x : Inputs} (h : Domain x) : b226.covers (v226 x) :=
  mul_sound (c:=b226) (c198 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c227 {x : Inputs} (h : Domain x) : b227.covers (v227 x) :=
  neg_exact (c:=b227) (c226 (x:=x) h) (by decide +kernel)
private theorem c228 {x : Inputs} (h : Domain x) : b228.covers (v228 x) :=
  add_exact (c:=b228) (c204 (x:=x) h) (c227 (x:=x) h) (by decide +kernel)
private theorem c229 {x : Inputs} (h : Domain x) : b229.covers (v229 x) :=
  mul_sound (c:=b229) (c207 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c230 {x : Inputs} (h : Domain x) : b230.covers (v230 x) :=
  neg_exact (c:=b230) (c229 (x:=x) h) (by decide +kernel)
private theorem c231 {x : Inputs} (h : Domain x) : b231.covers (v231 x) :=
  add_exact (c:=b231) (c210 (x:=x) h) (c230 (x:=x) h) (by decide +kernel)
private theorem c232 {x : Inputs} (h : Domain x) : b232.covers (v232 x) :=
  mul_sound (c:=b232) (c207 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c233 {x : Inputs} (h : Domain x) : b233.covers (v233 x) :=
  neg_exact (c:=b233) (c232 (x:=x) h) (by decide +kernel)
private theorem c234 {x : Inputs} (h : Domain x) : b234.covers (v234 x) :=
  add_exact (c:=b234) (c213 (x:=x) h) (c233 (x:=x) h) (by decide +kernel)
private theorem c235 {x : Inputs} (h : Domain x) : b235.covers (v235 x) :=
  inv_exact (c:=b235) (c225 (x:=x) h) (by decide +kernel)
private theorem c236 {x : Inputs} (h : Domain x) : b236.covers (v236 x) :=
  mul_sound (c:=b236) (c228 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c237 {x : Inputs} (h : Domain x) : b237.covers (v237 x) :=
  mul_sound (c:=b237) (c219 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c238 {x : Inputs} (h : Domain x) : b238.covers (v238 x) :=
  neg_exact (c:=b238) (c237 (x:=x) h) (by decide +kernel)
private theorem c239 {x : Inputs} (h : Domain x) : b239.covers (v239 x) :=
  add_exact (c:=b239) (c222 (x:=x) h) (c238 (x:=x) h) (by decide +kernel)
private theorem c240 {x : Inputs} (h : Domain x) : b240.covers (v240 x) :=
  mul_sound (c:=b240) (c219 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c241 {x : Inputs} (h : Domain x) : b241.covers (v241 x) :=
  neg_exact (c:=b241) (c240 (x:=x) h) (by decide +kernel)
private theorem c242 {x : Inputs} (h : Domain x) : b242.covers (v242 x) :=
  mul_sound (c:=b242) (c215 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c243 {x : Inputs} (h : Domain x) : b243.covers (v243 x) :=
  neg_exact (c:=b243) (c242 (x:=x) h) (by decide +kernel)
private theorem c244 {x : Inputs} (h : Domain x) : b244.covers (v244 x) :=
  add_exact (c:=b244) (c216 (x:=x) h) (c243 (x:=x) h) (by decide +kernel)
private theorem c245 {x : Inputs} (h : Domain x) : b245.covers (v245 x) :=
  mul_sound (c:=b245) (c215 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c246 {x : Inputs} (h : Domain x) : b246.covers (v246 x) :=
  neg_exact (c:=b246) (c245 (x:=x) h) (by decide +kernel)
private theorem c247 {x : Inputs} (h : Domain x) : b247.covers (v247 x) :=
  mul_sound (c:=b247) (c231 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c248 {x : Inputs} (h : Domain x) : b248.covers (v248 x) :=
  neg_exact (c:=b248) (c247 (x:=x) h) (by decide +kernel)
private theorem c249 {x : Inputs} (h : Domain x) : b249.covers (v249 x) :=
  add_exact (c:=b249) (c234 (x:=x) h) (c248 (x:=x) h) (by decide +kernel)
private theorem c250 {x : Inputs} (h : Domain x) : b250.covers (v250 x) :=
  mul_sound (c:=b250) (c231 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c251 {x : Inputs} (h : Domain x) : b251.covers (v251 x) :=
  neg_exact (c:=b251) (c250 (x:=x) h) (by decide +kernel)
private theorem c252 {x : Inputs} (h : Domain x) : b252.covers (v252 x) :=
  inv_exact (c:=b252) (c249 (x:=x) h) (by decide +kernel)
private theorem c253 {x : Inputs} (h : Domain x) : b253.covers (v253 x) :=
  mul_sound (c:=b253) (c251 (x:=x) h) (c252 (x:=x) h) (by decide +kernel)
private theorem c254 {x : Inputs} (h : Domain x) : b254.covers (v254 x) :=
  mul_sound (c:=b254) (c239 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c255 {x : Inputs} (h : Domain x) : b255.covers (v255 x) :=
  neg_exact (c:=b255) (c254 (x:=x) h) (by decide +kernel)
private theorem c256 {x : Inputs} (h : Domain x) : b256.covers (v256 x) :=
  add_exact (c:=b256) (c241 (x:=x) h) (c255 (x:=x) h) (by decide +kernel)
private theorem c257 {x : Inputs} (h : Domain x) : b257.covers (v257 x) :=
  mul_sound (c:=b257) (c244 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c258 {x : Inputs} (h : Domain x) : b258.covers (v258 x) :=
  neg_exact (c:=b258) (c257 (x:=x) h) (by decide +kernel)
private theorem c259 {x : Inputs} (h : Domain x) : b259.covers (v259 x) :=
  add_exact (c:=b259) (c246 (x:=x) h) (c258 (x:=x) h) (by decide +kernel)
private theorem c260 {x : Inputs} (h : Domain x) : b260.covers (v260 x) :=
  mul_sound (c:=b260) (c236 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c261 {x : Inputs} (h : Domain x) : b261.covers (v261 x) :=
  neg_exact (c:=b261) (c260 (x:=x) h) (by decide +kernel)
private theorem c262 {x : Inputs} (h : Domain x) : b262.covers (v262 x) :=
  add_exact (c:=b262) (c235 (x:=x) h) (c261 (x:=x) h) (by decide +kernel)
private theorem c263 {x : Inputs} (h : Domain x) : b263.covers (v263 x) :=
  mul_sound (c:=b263) (c140 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c264 {x : Inputs} (h : Domain x) : b264.covers (v264 x) :=
  add_exact (c:=b264) (c259 (x:=x) h) (c263 (x:=x) h) (by decide +kernel)
private theorem c265 {x : Inputs} (h : Domain x) : b265.covers (v265 x) :=
  mul_sound (c:=b265) (c140 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c266 {x : Inputs} (h : Domain x) : b266.covers (v266 x) :=
  add_exact (c:=b266) (c262 (x:=x) h) (c265 (x:=x) h) (by decide +kernel)
private theorem c267 {x : Inputs} (h : Domain x) : b267.covers (v267 x) :=
  mul_sound (c:=b267) (c140 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c268 {x : Inputs} (h : Domain x) : b268.covers (v268 x) :=
  add_exact (c:=b268) (c253 (x:=x) h) (c267 (x:=x) h) (by decide +kernel)
private theorem c269 {x : Inputs} (h : Domain x) : b269.covers (v269 x) :=
  mul_sound (c:=b269) (c140 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c270 {x : Inputs} (h : Domain x) : b270.covers (v270 x) :=
  mul_sound (c:=b270) (c141 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c271 {x : Inputs} (h : Domain x) : b271.covers (v271 x) :=
  add_exact (c:=b271) (c266 (x:=x) h) (c270 (x:=x) h) (by decide +kernel)
private theorem c272 {x : Inputs} (h : Domain x) : b272.covers (v272 x) :=
  mul_sound (c:=b272) (c141 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c273 {x : Inputs} (h : Domain x) : b273.covers (v273 x) :=
  add_exact (c:=b273) (c268 (x:=x) h) (c272 (x:=x) h) (by decide +kernel)
private theorem c274 {x : Inputs} (h : Domain x) : b274.covers (v274 x) :=
  mul_sound (c:=b274) (c141 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c275 {x : Inputs} (h : Domain x) : b275.covers (v275 x) :=
  add_exact (c:=b275) (c269 (x:=x) h) (c274 (x:=x) h) (by decide +kernel)
private theorem c276 {x : Inputs} (h : Domain x) : b276.covers (v276 x) :=
  mul_sound (c:=b276) (c141 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c277 {x : Inputs} (h : Domain x) : b277.covers (v277 x) :=
  mul_sound (c:=b277) (c142 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c278 {x : Inputs} (h : Domain x) : b278.covers (v278 x) :=
  add_exact (c:=b278) (c273 (x:=x) h) (c277 (x:=x) h) (by decide +kernel)
private theorem c279 {x : Inputs} (h : Domain x) : b279.covers (v279 x) :=
  mul_sound (c:=b279) (c142 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c280 {x : Inputs} (h : Domain x) : b280.covers (v280 x) :=
  add_exact (c:=b280) (c275 (x:=x) h) (c279 (x:=x) h) (by decide +kernel)
private theorem c281 {x : Inputs} (h : Domain x) : b281.covers (v281 x) :=
  mul_sound (c:=b281) (c142 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c282 {x : Inputs} (h : Domain x) : b282.covers (v282 x) :=
  add_exact (c:=b282) (c276 (x:=x) h) (c281 (x:=x) h) (by decide +kernel)
private theorem c283 {x : Inputs} (h : Domain x) : b283.covers (v283 x) :=
  mul_sound (c:=b283) (c142 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c284 {x : Inputs} (h : Domain x) : b284.covers (v284 x) :=
  mul_sound (c:=b284) (c143 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c285 {x : Inputs} (h : Domain x) : b285.covers (v285 x) :=
  add_exact (c:=b285) (c280 (x:=x) h) (c284 (x:=x) h) (by decide +kernel)
private theorem c286 {x : Inputs} (h : Domain x) : b286.covers (v286 x) :=
  mul_sound (c:=b286) (c143 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c287 {x : Inputs} (h : Domain x) : b287.covers (v287 x) :=
  add_exact (c:=b287) (c282 (x:=x) h) (c286 (x:=x) h) (by decide +kernel)
private theorem c288 {x : Inputs} (h : Domain x) : b288.covers (v288 x) :=
  mul_sound (c:=b288) (c143 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c289 {x : Inputs} (h : Domain x) : b289.covers (v289 x) :=
  add_exact (c:=b289) (c283 (x:=x) h) (c288 (x:=x) h) (by decide +kernel)
private theorem c290 {x : Inputs} (h : Domain x) : b290.covers (v290 x) :=
  mul_sound (c:=b290) (c143 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c291 {x : Inputs} (h : Domain x) : b291.covers (v291 x) :=
  mul_sound (c:=b291) (c144 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c292 {x : Inputs} (h : Domain x) : b292.covers (v292 x) :=
  neg_exact (c:=b292) (c291 (x:=x) h) (by decide +kernel)
private theorem c293 {x : Inputs} (h : Domain x) : b293.covers (v293 x) :=
  add_exact (c:=b293) (c278 (x:=x) h) (c292 (x:=x) h) (by decide +kernel)
private theorem c294 {x : Inputs} (h : Domain x) : b294.covers (v294 x) :=
  mul_sound (c:=b294) (c147 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c295 {x : Inputs} (h : Domain x) : b295.covers (v295 x) :=
  neg_exact (c:=b295) (c294 (x:=x) h) (by decide +kernel)
private theorem c296 {x : Inputs} (h : Domain x) : b296.covers (v296 x) :=
  add_exact (c:=b296) (c285 (x:=x) h) (c295 (x:=x) h) (by decide +kernel)
private theorem c297 {x : Inputs} (h : Domain x) : b297.covers (v297 x) :=
  mul_sound (c:=b297) (c148 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c298 {x : Inputs} (h : Domain x) : b298.covers (v298 x) :=
  neg_exact (c:=b298) (c297 (x:=x) h) (by decide +kernel)
private theorem c299 {x : Inputs} (h : Domain x) : b299.covers (v299 x) :=
  add_exact (c:=b299) (c287 (x:=x) h) (c298 (x:=x) h) (by decide +kernel)
private theorem c300 {x : Inputs} (h : Domain x) : b300.covers (v300 x) :=
  mul_sound (c:=b300) (c149 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c301 {x : Inputs} (h : Domain x) : b301.covers (v301 x) :=
  neg_exact (c:=b301) (c300 (x:=x) h) (by decide +kernel)
private theorem c302 {x : Inputs} (h : Domain x) : b302.covers (v302 x) :=
  add_exact (c:=b302) (c289 (x:=x) h) (c301 (x:=x) h) (by decide +kernel)
private theorem c303 {x : Inputs} (h : Domain x) : b303.covers (v303 x) :=
  mul_sound (c:=b303) (c144 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c304 {x : Inputs} (h : Domain x) : b304.covers (v304 x) :=
  neg_exact (c:=b304) (c303 (x:=x) h) (by decide +kernel)
private theorem c305 {x : Inputs} (h : Domain x) : b305.covers (v305 x) :=
  add_exact (c:=b305) (c271 (x:=x) h) (c304 (x:=x) h) (by decide +kernel)
private theorem c306 {x : Inputs} (h : Domain x) : b306.covers (v306 x) :=
  mul_sound (c:=b306) (c147 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c307 {x : Inputs} (h : Domain x) : b307.covers (v307 x) :=
  neg_exact (c:=b307) (c306 (x:=x) h) (by decide +kernel)
private theorem c308 {x : Inputs} (h : Domain x) : b308.covers (v308 x) :=
  add_exact (c:=b308) (c293 (x:=x) h) (c307 (x:=x) h) (by decide +kernel)
private theorem c309 {x : Inputs} (h : Domain x) : b309.covers (v309 x) :=
  mul_sound (c:=b309) (c148 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c310 {x : Inputs} (h : Domain x) : b310.covers (v310 x) :=
  neg_exact (c:=b310) (c309 (x:=x) h) (by decide +kernel)
private theorem c311 {x : Inputs} (h : Domain x) : b311.covers (v311 x) :=
  add_exact (c:=b311) (c296 (x:=x) h) (c310 (x:=x) h) (by decide +kernel)
private theorem c312 {x : Inputs} (h : Domain x) : b312.covers (v312 x) :=
  mul_sound (c:=b312) (c149 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c313 {x : Inputs} (h : Domain x) : b313.covers (v313 x) :=
  neg_exact (c:=b313) (c312 (x:=x) h) (by decide +kernel)
private theorem c314 {x : Inputs} (h : Domain x) : b314.covers (v314 x) :=
  add_exact (c:=b314) (c299 (x:=x) h) (c313 (x:=x) h) (by decide +kernel)
private theorem c315 {x : Inputs} (h : Domain x) : b315.covers (v315 x) :=
  mul_sound (c:=b315) (c144 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c316 {x : Inputs} (h : Domain x) : b316.covers (v316 x) :=
  neg_exact (c:=b316) (c315 (x:=x) h) (by decide +kernel)
private theorem c317 {x : Inputs} (h : Domain x) : b317.covers (v317 x) :=
  add_exact (c:=b317) (c264 (x:=x) h) (c316 (x:=x) h) (by decide +kernel)
private theorem c318 {x : Inputs} (h : Domain x) : b318.covers (v318 x) :=
  mul_sound (c:=b318) (c147 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c319 {x : Inputs} (h : Domain x) : b319.covers (v319 x) :=
  neg_exact (c:=b319) (c318 (x:=x) h) (by decide +kernel)
private theorem c320 {x : Inputs} (h : Domain x) : b320.covers (v320 x) :=
  add_exact (c:=b320) (c305 (x:=x) h) (c319 (x:=x) h) (by decide +kernel)
private theorem c321 {x : Inputs} (h : Domain x) : b321.covers (v321 x) :=
  mul_sound (c:=b321) (c148 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c322 {x : Inputs} (h : Domain x) : b322.covers (v322 x) :=
  neg_exact (c:=b322) (c321 (x:=x) h) (by decide +kernel)
private theorem c323 {x : Inputs} (h : Domain x) : b323.covers (v323 x) :=
  add_exact (c:=b323) (c308 (x:=x) h) (c322 (x:=x) h) (by decide +kernel)
private theorem c324 {x : Inputs} (h : Domain x) : b324.covers (v324 x) :=
  mul_sound (c:=b324) (c149 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c325 {x : Inputs} (h : Domain x) : b325.covers (v325 x) :=
  neg_exact (c:=b325) (c324 (x:=x) h) (by decide +kernel)
private theorem c326 {x : Inputs} (h : Domain x) : b326.covers (v326 x) :=
  add_exact (c:=b326) (c311 (x:=x) h) (c325 (x:=x) h) (by decide +kernel)
private theorem c327 {x : Inputs} (h : Domain x) : b327.covers (v327 x) :=
  mul_sound (c:=b327) (c144 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c328 {x : Inputs} (h : Domain x) : b328.covers (v328 x) :=
  neg_exact (c:=b328) (c327 (x:=x) h) (by decide +kernel)
private theorem c329 {x : Inputs} (h : Domain x) : b329.covers (v329 x) :=
  add_exact (c:=b329) (c256 (x:=x) h) (c328 (x:=x) h) (by decide +kernel)
private theorem c330 {x : Inputs} (h : Domain x) : b330.covers (v330 x) :=
  mul_sound (c:=b330) (c147 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c331 {x : Inputs} (h : Domain x) : b331.covers (v331 x) :=
  neg_exact (c:=b331) (c330 (x:=x) h) (by decide +kernel)
private theorem c332 {x : Inputs} (h : Domain x) : b332.covers (v332 x) :=
  add_exact (c:=b332) (c317 (x:=x) h) (c331 (x:=x) h) (by decide +kernel)
private theorem c333 {x : Inputs} (h : Domain x) : b333.covers (v333 x) :=
  mul_sound (c:=b333) (c148 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c334 {x : Inputs} (h : Domain x) : b334.covers (v334 x) :=
  neg_exact (c:=b334) (c333 (x:=x) h) (by decide +kernel)
private theorem c335 {x : Inputs} (h : Domain x) : b335.covers (v335 x) :=
  add_exact (c:=b335) (c320 (x:=x) h) (c334 (x:=x) h) (by decide +kernel)
private theorem c336 {x : Inputs} (h : Domain x) : b336.covers (v336 x) :=
  mul_sound (c:=b336) (c149 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c337 {x : Inputs} (h : Domain x) : b337.covers (v337 x) :=
  neg_exact (c:=b337) (c336 (x:=x) h) (by decide +kernel)
private theorem c338 {x : Inputs} (h : Domain x) : b338.covers (v338 x) :=
  add_exact (c:=b338) (c323 (x:=x) h) (c337 (x:=x) h) (by decide +kernel)
private theorem c339 {x : Inputs} (h : Domain x) : b339.covers (v339 x) :=
  mul_sound (c:=b339) (c144 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c340 {x : Inputs} (h : Domain x) : b340.covers (v340 x) :=
  neg_exact (c:=b340) (c339 (x:=x) h) (by decide +kernel)
private theorem c341 {x : Inputs} (h : Domain x) : b341.covers (v341 x) :=
  mul_sound (c:=b341) (c147 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c342 {x : Inputs} (h : Domain x) : b342.covers (v342 x) :=
  neg_exact (c:=b342) (c341 (x:=x) h) (by decide +kernel)
private theorem c343 {x : Inputs} (h : Domain x) : b343.covers (v343 x) :=
  add_exact (c:=b343) (c329 (x:=x) h) (c342 (x:=x) h) (by decide +kernel)
private theorem c344 {x : Inputs} (h : Domain x) : b344.covers (v344 x) :=
  mul_sound (c:=b344) (c148 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c345 {x : Inputs} (h : Domain x) : b345.covers (v345 x) :=
  neg_exact (c:=b345) (c344 (x:=x) h) (by decide +kernel)
private theorem c346 {x : Inputs} (h : Domain x) : b346.covers (v346 x) :=
  add_exact (c:=b346) (c332 (x:=x) h) (c345 (x:=x) h) (by decide +kernel)
private theorem c347 {x : Inputs} (h : Domain x) : b347.covers (v347 x) :=
  mul_sound (c:=b347) (c149 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c348 {x : Inputs} (h : Domain x) : b348.covers (v348 x) :=
  neg_exact (c:=b348) (c347 (x:=x) h) (by decide +kernel)
private theorem c349 {x : Inputs} (h : Domain x) : b349.covers (v349 x) :=
  add_exact (c:=b349) (c335 (x:=x) h) (c348 (x:=x) h) (by decide +kernel)
private theorem c350 {x : Inputs} (h : Domain x) : b350.covers (v350 x) :=
  mul_sound (c:=b350) (c65 (x:=x) h) (c68 (x:=x)) (by decide +kernel)
private theorem c351 {x : Inputs} : b351.covers (v351 x) :=
  const_exact (b:=b351) (n:=1) (d:=3) (by decide +kernel)
private theorem c352 {x : Inputs} (h : Domain x) : b352.covers (v352 x) :=
  mul_sound (c:=b352) (c63 (x:=x) h) (c351 (x:=x)) (by decide +kernel)
private theorem c353 {x : Inputs} (h : Domain x) : b353.covers (v353 x) :=
  mul_sound (c:=b353) (c61 (x:=x) h) (c83 (x:=x)) (by decide +kernel)
private theorem c354 {x : Inputs} : b354.covers (v354 x) :=
  const_exact (b:=b354) (n:=1) (d:=5) (by decide +kernel)
private theorem c355 {x : Inputs} (h : Domain x) : b355.covers (v355 x) :=
  mul_sound (c:=b355) (c65 (x:=x) h) (c351 (x:=x)) (by decide +kernel)
private theorem c356 {x : Inputs} (h : Domain x) : b356.covers (v356 x) :=
  mul_sound (c:=b356) (c63 (x:=x) h) (c83 (x:=x)) (by decide +kernel)
private theorem c357 {x : Inputs} (h : Domain x) : b357.covers (v357 x) :=
  mul_sound (c:=b357) (c61 (x:=x) h) (c354 (x:=x)) (by decide +kernel)
private theorem c358 {x : Inputs} (h : Domain x) : b358.covers (v358 x) :=
  mul_sound (c:=b358) (c31 (x:=x)) (c355 (x:=x) h) (by decide +kernel)
private theorem c359 {x : Inputs} (h : Domain x) : b359.covers (v359 x) :=
  mul_sound (c:=b359) (c31 (x:=x)) (c356 (x:=x) h) (by decide +kernel)
private theorem c360 {x : Inputs} (h : Domain x) : b360.covers (v360 x) :=
  mul_sound (c:=b360) (c31 (x:=x)) (c357 (x:=x) h) (by decide +kernel)
private theorem c361 {x : Inputs} : b361.covers (v361 x) :=
  const_exact (b:=b361) (n:=(-1)) (d:=6) (by decide +kernel)
private theorem c362 {x : Inputs} (h : Domain x) : b362.covers (v362 x) :=
  add_exact (c:=b362) (c352 (x:=x) h) (c358 (x:=x) h) (by decide +kernel)
private theorem c363 {x : Inputs} (h : Domain x) : b363.covers (v363 x) :=
  add_exact (c:=b363) (c353 (x:=x) h) (c359 (x:=x) h) (by decide +kernel)
private theorem c364 {x : Inputs} (h : Domain x) : b364.covers (v364 x) :=
  add_exact (c:=b364) (c354 (x:=x)) (c360 (x:=x) h) (by decide +kernel)
private theorem c365 {x : Inputs} (h : Domain x) : b365.covers (v365 x) :=
  mul_sound (c:=b365) (c256 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c366 {x : Inputs} (h : Domain x) : b366.covers (v366 x) :=
  mul_sound (c:=b366) (c259 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c367 {x : Inputs} (h : Domain x) : b367.covers (v367 x) :=
  mul_sound (c:=b367) (c262 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c368 {x : Inputs} (h : Domain x) : b368.covers (v368 x) :=
  mul_sound (c:=b368) (c253 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c369 {x : Inputs} (h : Domain x) : b369.covers (v369 x) :=
  mul_sound (c:=b369) (c256 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c370 {x : Inputs} (h : Domain x) : b370.covers (v370 x) :=
  add_exact (c:=b370) (c366 (x:=x) h) (c369 (x:=x) h) (by decide +kernel)
private theorem c371 {x : Inputs} (h : Domain x) : b371.covers (v371 x) :=
  mul_sound (c:=b371) (c259 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c372 {x : Inputs} (h : Domain x) : b372.covers (v372 x) :=
  add_exact (c:=b372) (c367 (x:=x) h) (c371 (x:=x) h) (by decide +kernel)
private theorem c373 {x : Inputs} (h : Domain x) : b373.covers (v373 x) :=
  mul_sound (c:=b373) (c262 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c374 {x : Inputs} (h : Domain x) : b374.covers (v374 x) :=
  add_exact (c:=b374) (c368 (x:=x) h) (c373 (x:=x) h) (by decide +kernel)
private theorem c375 {x : Inputs} (h : Domain x) : b375.covers (v375 x) :=
  mul_sound (c:=b375) (c253 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c376 {x : Inputs} (h : Domain x) : b376.covers (v376 x) :=
  mul_sound (c:=b376) (c256 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c377 {x : Inputs} (h : Domain x) : b377.covers (v377 x) :=
  add_exact (c:=b377) (c372 (x:=x) h) (c376 (x:=x) h) (by decide +kernel)
private theorem c378 {x : Inputs} (h : Domain x) : b378.covers (v378 x) :=
  mul_sound (c:=b378) (c259 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c379 {x : Inputs} (h : Domain x) : b379.covers (v379 x) :=
  add_exact (c:=b379) (c374 (x:=x) h) (c378 (x:=x) h) (by decide +kernel)
private theorem c380 {x : Inputs} (h : Domain x) : b380.covers (v380 x) :=
  mul_sound (c:=b380) (c262 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c381 {x : Inputs} (h : Domain x) : b381.covers (v381 x) :=
  add_exact (c:=b381) (c375 (x:=x) h) (c380 (x:=x) h) (by decide +kernel)
private theorem c382 {x : Inputs} (h : Domain x) : b382.covers (v382 x) :=
  mul_sound (c:=b382) (c253 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c383 {x : Inputs} (h : Domain x) : b383.covers (v383 x) :=
  mul_sound (c:=b383) (c256 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c384 {x : Inputs} (h : Domain x) : b384.covers (v384 x) :=
  add_exact (c:=b384) (c379 (x:=x) h) (c383 (x:=x) h) (by decide +kernel)
private theorem c385 {x : Inputs} (h : Domain x) : b385.covers (v385 x) :=
  mul_sound (c:=b385) (c259 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c386 {x : Inputs} (h : Domain x) : b386.covers (v386 x) :=
  add_exact (c:=b386) (c381 (x:=x) h) (c385 (x:=x) h) (by decide +kernel)
private theorem c387 {x : Inputs} (h : Domain x) : b387.covers (v387 x) :=
  mul_sound (c:=b387) (c262 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c388 {x : Inputs} (h : Domain x) : b388.covers (v388 x) :=
  add_exact (c:=b388) (c382 (x:=x) h) (c387 (x:=x) h) (by decide +kernel)
private theorem c389 {x : Inputs} (h : Domain x) : b389.covers (v389 x) :=
  mul_sound (c:=b389) (c253 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c390 {x : Inputs} (h : Domain x) : b390.covers (v390 x) :=
  mul_sound (c:=b390) (c256 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c391 {x : Inputs} (h : Domain x) : b391.covers (v391 x) :=
  add_exact (c:=b391) (c386 (x:=x) h) (c390 (x:=x) h) (by decide +kernel)
private theorem c392 {x : Inputs} (h : Domain x) : b392.covers (v392 x) :=
  mul_sound (c:=b392) (c259 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c393 {x : Inputs} (h : Domain x) : b393.covers (v393 x) :=
  add_exact (c:=b393) (c388 (x:=x) h) (c392 (x:=x) h) (by decide +kernel)
private theorem c394 {x : Inputs} (h : Domain x) : b394.covers (v394 x) :=
  mul_sound (c:=b394) (c262 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c395 {x : Inputs} (h : Domain x) : b395.covers (v395 x) :=
  add_exact (c:=b395) (c389 (x:=x) h) (c394 (x:=x) h) (by decide +kernel)
private theorem c396 {x : Inputs} (h : Domain x) : b396.covers (v396 x) :=
  mul_sound (c:=b396) (c253 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c397 {x : Inputs} (h : Domain x) : b397.covers (v397 x) :=
  mul_sound (c:=b397) (c144 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c398 {x : Inputs} (h : Domain x) : b398.covers (v398 x) :=
  neg_exact (c:=b398) (c397 (x:=x) h) (by decide +kernel)
private theorem c399 {x : Inputs} (h : Domain x) : b399.covers (v399 x) :=
  add_exact (c:=b399) (c384 (x:=x) h) (c398 (x:=x) h) (by decide +kernel)
private theorem c400 {x : Inputs} (h : Domain x) : b400.covers (v400 x) :=
  mul_sound (c:=b400) (c147 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c401 {x : Inputs} (h : Domain x) : b401.covers (v401 x) :=
  neg_exact (c:=b401) (c400 (x:=x) h) (by decide +kernel)
private theorem c402 {x : Inputs} (h : Domain x) : b402.covers (v402 x) :=
  add_exact (c:=b402) (c391 (x:=x) h) (c401 (x:=x) h) (by decide +kernel)
private theorem c403 {x : Inputs} (h : Domain x) : b403.covers (v403 x) :=
  mul_sound (c:=b403) (c148 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c404 {x : Inputs} (h : Domain x) : b404.covers (v404 x) :=
  neg_exact (c:=b404) (c403 (x:=x) h) (by decide +kernel)
private theorem c405 {x : Inputs} (h : Domain x) : b405.covers (v405 x) :=
  add_exact (c:=b405) (c393 (x:=x) h) (c404 (x:=x) h) (by decide +kernel)
private theorem c406 {x : Inputs} (h : Domain x) : b406.covers (v406 x) :=
  mul_sound (c:=b406) (c149 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c407 {x : Inputs} (h : Domain x) : b407.covers (v407 x) :=
  neg_exact (c:=b407) (c406 (x:=x) h) (by decide +kernel)
private theorem c408 {x : Inputs} (h : Domain x) : b408.covers (v408 x) :=
  add_exact (c:=b408) (c395 (x:=x) h) (c407 (x:=x) h) (by decide +kernel)
private theorem c409 {x : Inputs} (h : Domain x) : b409.covers (v409 x) :=
  mul_sound (c:=b409) (c144 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c410 {x : Inputs} (h : Domain x) : b410.covers (v410 x) :=
  neg_exact (c:=b410) (c409 (x:=x) h) (by decide +kernel)
private theorem c411 {x : Inputs} (h : Domain x) : b411.covers (v411 x) :=
  add_exact (c:=b411) (c377 (x:=x) h) (c410 (x:=x) h) (by decide +kernel)
private theorem c412 {x : Inputs} (h : Domain x) : b412.covers (v412 x) :=
  mul_sound (c:=b412) (c147 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c413 {x : Inputs} (h : Domain x) : b413.covers (v413 x) :=
  neg_exact (c:=b413) (c412 (x:=x) h) (by decide +kernel)
private theorem c414 {x : Inputs} (h : Domain x) : b414.covers (v414 x) :=
  add_exact (c:=b414) (c399 (x:=x) h) (c413 (x:=x) h) (by decide +kernel)
private theorem c415 {x : Inputs} (h : Domain x) : b415.covers (v415 x) :=
  mul_sound (c:=b415) (c148 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c416 {x : Inputs} (h : Domain x) : b416.covers (v416 x) :=
  neg_exact (c:=b416) (c415 (x:=x) h) (by decide +kernel)
private theorem c417 {x : Inputs} (h : Domain x) : b417.covers (v417 x) :=
  add_exact (c:=b417) (c402 (x:=x) h) (c416 (x:=x) h) (by decide +kernel)
private theorem c418 {x : Inputs} (h : Domain x) : b418.covers (v418 x) :=
  mul_sound (c:=b418) (c149 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c419 {x : Inputs} (h : Domain x) : b419.covers (v419 x) :=
  neg_exact (c:=b419) (c418 (x:=x) h) (by decide +kernel)
private theorem c420 {x : Inputs} (h : Domain x) : b420.covers (v420 x) :=
  add_exact (c:=b420) (c405 (x:=x) h) (c419 (x:=x) h) (by decide +kernel)
private theorem c421 {x : Inputs} (h : Domain x) : b421.covers (v421 x) :=
  mul_sound (c:=b421) (c144 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c422 {x : Inputs} (h : Domain x) : b422.covers (v422 x) :=
  neg_exact (c:=b422) (c421 (x:=x) h) (by decide +kernel)
private theorem c423 {x : Inputs} (h : Domain x) : b423.covers (v423 x) :=
  add_exact (c:=b423) (c370 (x:=x) h) (c422 (x:=x) h) (by decide +kernel)
private theorem c424 {x : Inputs} (h : Domain x) : b424.covers (v424 x) :=
  mul_sound (c:=b424) (c147 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c425 {x : Inputs} (h : Domain x) : b425.covers (v425 x) :=
  neg_exact (c:=b425) (c424 (x:=x) h) (by decide +kernel)
private theorem c426 {x : Inputs} (h : Domain x) : b426.covers (v426 x) :=
  add_exact (c:=b426) (c411 (x:=x) h) (c425 (x:=x) h) (by decide +kernel)
private theorem c427 {x : Inputs} (h : Domain x) : b427.covers (v427 x) :=
  mul_sound (c:=b427) (c148 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c428 {x : Inputs} (h : Domain x) : b428.covers (v428 x) :=
  neg_exact (c:=b428) (c427 (x:=x) h) (by decide +kernel)
private theorem c429 {x : Inputs} (h : Domain x) : b429.covers (v429 x) :=
  add_exact (c:=b429) (c414 (x:=x) h) (c428 (x:=x) h) (by decide +kernel)
private theorem c430 {x : Inputs} (h : Domain x) : b430.covers (v430 x) :=
  mul_sound (c:=b430) (c149 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c431 {x : Inputs} (h : Domain x) : b431.covers (v431 x) :=
  neg_exact (c:=b431) (c430 (x:=x) h) (by decide +kernel)
private theorem c432 {x : Inputs} (h : Domain x) : b432.covers (v432 x) :=
  add_exact (c:=b432) (c417 (x:=x) h) (c431 (x:=x) h) (by decide +kernel)
private theorem c433 {x : Inputs} (h : Domain x) : b433.covers (v433 x) :=
  mul_sound (c:=b433) (c144 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c434 {x : Inputs} (h : Domain x) : b434.covers (v434 x) :=
  neg_exact (c:=b434) (c433 (x:=x) h) (by decide +kernel)
private theorem c435 {x : Inputs} (h : Domain x) : b435.covers (v435 x) :=
  add_exact (c:=b435) (c365 (x:=x) h) (c434 (x:=x) h) (by decide +kernel)
private theorem c436 {x : Inputs} (h : Domain x) : b436.covers (v436 x) :=
  mul_sound (c:=b436) (c147 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c437 {x : Inputs} (h : Domain x) : b437.covers (v437 x) :=
  neg_exact (c:=b437) (c436 (x:=x) h) (by decide +kernel)
private theorem c438 {x : Inputs} (h : Domain x) : b438.covers (v438 x) :=
  add_exact (c:=b438) (c423 (x:=x) h) (c437 (x:=x) h) (by decide +kernel)
private theorem c439 {x : Inputs} (h : Domain x) : b439.covers (v439 x) :=
  mul_sound (c:=b439) (c148 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c440 {x : Inputs} (h : Domain x) : b440.covers (v440 x) :=
  neg_exact (c:=b440) (c439 (x:=x) h) (by decide +kernel)
private theorem c441 {x : Inputs} (h : Domain x) : b441.covers (v441 x) :=
  add_exact (c:=b441) (c426 (x:=x) h) (c440 (x:=x) h) (by decide +kernel)
private theorem c442 {x : Inputs} (h : Domain x) : b442.covers (v442 x) :=
  mul_sound (c:=b442) (c149 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c443 {x : Inputs} (h : Domain x) : b443.covers (v443 x) :=
  neg_exact (c:=b443) (c442 (x:=x) h) (by decide +kernel)
private theorem c444 {x : Inputs} (h : Domain x) : b444.covers (v444 x) :=
  add_exact (c:=b444) (c429 (x:=x) h) (c443 (x:=x) h) (by decide +kernel)
private theorem c445 {x : Inputs} (h : Domain x) : b445.covers (v445 x) :=
  mul_sound (c:=b445) (c144 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c446 {x : Inputs} (h : Domain x) : b446.covers (v446 x) :=
  neg_exact (c:=b446) (c445 (x:=x) h) (by decide +kernel)
private theorem c447 {x : Inputs} (h : Domain x) : b447.covers (v447 x) :=
  mul_sound (c:=b447) (c147 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c448 {x : Inputs} (h : Domain x) : b448.covers (v448 x) :=
  neg_exact (c:=b448) (c447 (x:=x) h) (by decide +kernel)
private theorem c449 {x : Inputs} (h : Domain x) : b449.covers (v449 x) :=
  add_exact (c:=b449) (c435 (x:=x) h) (c448 (x:=x) h) (by decide +kernel)
private theorem c450 {x : Inputs} (h : Domain x) : b450.covers (v450 x) :=
  mul_sound (c:=b450) (c148 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c451 {x : Inputs} (h : Domain x) : b451.covers (v451 x) :=
  neg_exact (c:=b451) (c450 (x:=x) h) (by decide +kernel)
private theorem c452 {x : Inputs} (h : Domain x) : b452.covers (v452 x) :=
  add_exact (c:=b452) (c438 (x:=x) h) (c451 (x:=x) h) (by decide +kernel)
private theorem c453 {x : Inputs} (h : Domain x) : b453.covers (v453 x) :=
  mul_sound (c:=b453) (c149 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c454 {x : Inputs} (h : Domain x) : b454.covers (v454 x) :=
  neg_exact (c:=b454) (c453 (x:=x) h) (by decide +kernel)
private theorem c455 {x : Inputs} (h : Domain x) : b455.covers (v455 x) :=
  add_exact (c:=b455) (c441 (x:=x) h) (c454 (x:=x) h) (by decide +kernel)
private theorem c456 {x : Inputs} (h : Domain x) : b456.covers (v456 x) :=
  mul_sound (c:=b456) (c144 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c457 {x : Inputs} (h : Domain x) : b457.covers (v457 x) :=
  neg_exact (c:=b457) (c456 (x:=x) h) (by decide +kernel)
private theorem c458 {x : Inputs} (h : Domain x) : b458.covers (v458 x) :=
  mul_sound (c:=b458) (c147 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c459 {x : Inputs} (h : Domain x) : b459.covers (v459 x) :=
  neg_exact (c:=b459) (c458 (x:=x) h) (by decide +kernel)
private theorem c460 {x : Inputs} (h : Domain x) : b460.covers (v460 x) :=
  add_exact (c:=b460) (c446 (x:=x) h) (c459 (x:=x) h) (by decide +kernel)
private theorem c461 {x : Inputs} (h : Domain x) : b461.covers (v461 x) :=
  mul_sound (c:=b461) (c148 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c462 {x : Inputs} (h : Domain x) : b462.covers (v462 x) :=
  neg_exact (c:=b462) (c461 (x:=x) h) (by decide +kernel)
private theorem c463 {x : Inputs} (h : Domain x) : b463.covers (v463 x) :=
  add_exact (c:=b463) (c449 (x:=x) h) (c462 (x:=x) h) (by decide +kernel)
private theorem c464 {x : Inputs} (h : Domain x) : b464.covers (v464 x) :=
  mul_sound (c:=b464) (c149 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c465 {x : Inputs} (h : Domain x) : b465.covers (v465 x) :=
  neg_exact (c:=b465) (c464 (x:=x) h) (by decide +kernel)
private theorem c466 {x : Inputs} (h : Domain x) : b466.covers (v466 x) :=
  add_exact (c:=b466) (c452 (x:=x) h) (c465 (x:=x) h) (by decide +kernel)
private theorem c467 {x : Inputs} (h : Domain x) : b467.covers (v467 x) :=
  mul_sound (c:=b467) (c3 (x:=x) h) (c466 (x:=x) h) (by decide +kernel)
private theorem c468 {x : Inputs} (h : Domain x) : b468.covers (v468 x) :=
  add_exact (c:=b468) (c463 (x:=x) h) (c467 (x:=x) h) (by decide +kernel)
private theorem c469 {x : Inputs} (h : Domain x) : b469.covers (v469 x) :=
  mul_sound (c:=b469) (c3 (x:=x) h) (c468 (x:=x) h) (by decide +kernel)
private theorem c470 {x : Inputs} (h : Domain x) : b470.covers (v470 x) :=
  add_exact (c:=b470) (c460 (x:=x) h) (c469 (x:=x) h) (by decide +kernel)
private theorem c471 {x : Inputs} (h : Domain x) : b471.covers (v471 x) :=
  mul_sound (c:=b471) (c3 (x:=x) h) (c470 (x:=x) h) (by decide +kernel)
private theorem c472 {x : Inputs} (h : Domain x) : b472.covers (v472 x) :=
  add_exact (c:=b472) (c457 (x:=x) h) (c471 (x:=x) h) (by decide +kernel)
private theorem c473 {x : Inputs} (h : Domain x) : b473.covers (v473 x) :=
  mul_sound (c:=b473) (c3 (x:=x) h) (c349 (x:=x) h) (by decide +kernel)
private theorem c474 {x : Inputs} (h : Domain x) : b474.covers (v474 x) :=
  add_exact (c:=b474) (c346 (x:=x) h) (c473 (x:=x) h) (by decide +kernel)
private theorem c475 {x : Inputs} (h : Domain x) : b475.covers (v475 x) :=
  mul_sound (c:=b475) (c3 (x:=x) h) (c474 (x:=x) h) (by decide +kernel)
private theorem c476 {x : Inputs} (h : Domain x) : b476.covers (v476 x) :=
  add_exact (c:=b476) (c343 (x:=x) h) (c475 (x:=x) h) (by decide +kernel)
private theorem c477 {x : Inputs} (h : Domain x) : b477.covers (v477 x) :=
  mul_sound (c:=b477) (c3 (x:=x) h) (c476 (x:=x) h) (by decide +kernel)
private theorem c478 {x : Inputs} (h : Domain x) : b478.covers (v478 x) :=
  add_exact (c:=b478) (c340 (x:=x) h) (c477 (x:=x) h) (by decide +kernel)
private theorem c479 {x : Inputs} (h : Domain x) : b479.covers (v479 x) :=
  inv_exact (c:=b479) (c478 (x:=x) h) (by decide +kernel)
private theorem c480 {x : Inputs} (h : Domain x) : b480.covers (v480 x) :=
  mul_sound (c:=b480) (c472 (x:=x) h) (c479 (x:=x) h) (by decide +kernel)
private theorem c481 {x : Inputs} (h : Domain x) : b481.covers (v481 x) :=
  mul_sound (c:=b481) (c340 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c482 {x : Inputs} (h : Domain x) : b482.covers (v482 x) :=
  mul_sound (c:=b482) (c343 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c483 {x : Inputs} (h : Domain x) : b483.covers (v483 x) :=
  mul_sound (c:=b483) (c346 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c484 {x : Inputs} (h : Domain x) : b484.covers (v484 x) :=
  mul_sound (c:=b484) (c349 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c485 {x : Inputs} (h : Domain x) : b485.covers (v485 x) :=
  mul_sound (c:=b485) (c31 (x:=x)) (c481 (x:=x) h) (by decide +kernel)
private theorem c486 {x : Inputs} (h : Domain x) : b486.covers (v486 x) :=
  mul_sound (c:=b486) (c31 (x:=x)) (c482 (x:=x) h) (by decide +kernel)
private theorem c487 {x : Inputs} (h : Domain x) : b487.covers (v487 x) :=
  mul_sound (c:=b487) (c31 (x:=x)) (c483 (x:=x) h) (by decide +kernel)
private theorem c488 {x : Inputs} (h : Domain x) : b488.covers (v488 x) :=
  mul_sound (c:=b488) (c31 (x:=x)) (c484 (x:=x) h) (by decide +kernel)
private theorem c489 {x : Inputs} (h : Domain x) : b489.covers (v489 x) :=
  add_exact (c:=b489) (c457 (x:=x) h) (c485 (x:=x) h) (by decide +kernel)
private theorem c490 {x : Inputs} (h : Domain x) : b490.covers (v490 x) :=
  add_exact (c:=b490) (c460 (x:=x) h) (c486 (x:=x) h) (by decide +kernel)
private theorem c491 {x : Inputs} (h : Domain x) : b491.covers (v491 x) :=
  add_exact (c:=b491) (c463 (x:=x) h) (c487 (x:=x) h) (by decide +kernel)
private theorem c492 {x : Inputs} (h : Domain x) : b492.covers (v492 x) :=
  add_exact (c:=b492) (c466 (x:=x) h) (c488 (x:=x) h) (by decide +kernel)
private theorem c493 {x : Inputs} (h : Domain x) : b493.covers (v493 x) :=
  mul_sound (c:=b493) (c130 (x:=x) h) (c492 (x:=x) h) (by decide +kernel)
private theorem c494 {x : Inputs} (h : Domain x) : b494.covers (v494 x) :=
  add_exact (c:=b494) (c491 (x:=x) h) (c493 (x:=x) h) (by decide +kernel)
private theorem c495 {x : Inputs} (h : Domain x) : b495.covers (v495 x) :=
  mul_sound (c:=b495) (c130 (x:=x) h) (c494 (x:=x) h) (by decide +kernel)
private theorem c496 {x : Inputs} (h : Domain x) : b496.covers (v496 x) :=
  add_exact (c:=b496) (c490 (x:=x) h) (c495 (x:=x) h) (by decide +kernel)
private theorem c497 {x : Inputs} (h : Domain x) : b497.covers (v497 x) :=
  mul_sound (c:=b497) (c130 (x:=x) h) (c496 (x:=x) h) (by decide +kernel)
private theorem c498 {x : Inputs} (h : Domain x) : b498.covers (v498 x) :=
  add_exact (c:=b498) (c489 (x:=x) h) (c497 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : v498 x<0 :=
  negative_of_box (c498 h) (by decide +kernel)
end End0
namespace End1
def b0 : Box := ⟨45040224444887847363393660467589000000000000000000000000000000000000000000000000000000,45040224444887847363393660467589000000000000000000000000000000000000000000000000000000⟩
def b1 : Box := ⟨47744274615695296768863744640326321060777929110461400732183500406671208246170180483742,47744274615695296768863744640326321060777929110461400732183500406671208246972009896770⟩
def b2 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b3 : Box := ⟨79378956339712062309928991082191816116692342585118316292232700162200312987364762831827,79378956339712062309928991082191816116692342585118316292241516369831480143674528355857⟩
def b4 : Box := ⟨4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b5 : Box := ⟨1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000,1891689426685289589262533739638738000000000000000000000000000000000000000000000000000000⟩
def b6 : Box := ⟨-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b7 : Box := ⟨-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000,-6508310573314710410737466260361262000000000000000000000000000000000000000000000000000000⟩
def b8 : Box := ⟨-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000,-2931357689791312603291434563173359888735945831084270316149821373180000000000000000000000⟩
def b9 : Box := ⟨5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b10 : Box := ⟨2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000,2668642310208687396708565436826640111264054168915729683850178626820000000000000000000000⟩
def b11 : Box := ⟨1201962486149232998653474041964563495011038328376967493597382251404749137054626865357151,1201962486149232998653474041964563495011038328376967493597382251404749137054626865357152⟩
def b12 : Box := ⟨-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b13 : Box := ⟨-198037513850767001346525958035436504988961671623032506402617748595250862945373134642849,-198037513850767001346525958035436504988961671623032506402617748595250862945373134642848⟩
def b14 : Box := ⟨-89196540723461315467218183675637720129829351951841519389260263496756314129441804678370,-89196540723461315467218183675637720129829351951841519389260263496756314129441804678368⟩
def b15 : Box := ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b16 : Box := ⟨10803459276538684532781816324362279870170648048158480610739736503243685870558195321630,10803459276538684532781816324362279870170648048158480610739736503243685870558195321632⟩
def b17 : Box := ⟨13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b18 : Box := ⟨5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000,5945309626725195851967963181721748000000000000000000000000000000000000000000000000000000⟩
def b19 : Box := ⟨-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b20 : Box := ⟨-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000,-27054690373274804148032036818278252000000000000000000000000000000000000000000000000000000⟩
def b21 : Box := ⟨-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000,-12185493266992437536328490217977147936027258326264849565042295744280000000000000000000000⟩
def b22 : Box := ⟨30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b23 : Box := ⟨17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000,17814506733007562463671509782022852063972741673735150434957704255720000000000000000000000⟩
def b24 : Box := ⟨8023693816296263593461737733134624523762606766602894048112920662269211573600255862551047,8023693816296263593461737733134624523762606766602894048112920662269211573600255862551048⟩
def b25 : Box := ⟨-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b26 : Box := ⟨-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448953,-3976306183703736406538262266865375476237393233397105951887079337730788426399744137448952⟩
def b27 : Box := ⟨-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121827,-1790937229756117359131446320666986728999486606710685062085976485448697059778373603121825⟩
def b28 : Box := ⟨2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b29 : Box := ⟨209062770243882640868553679333013271000513393289314937914023514551302940221626396878173,209062770243882640868553679333013271000513393289314937914023514551302940221626396878175⟩
def b30 : Box := ⟨94162340948544945920599106362872018744846381069729787884340489104491876515502514628164,94162340948544945920599106362872018744846381069729787884340489104491876515502514628166⟩
def b31 : Box := ⟨-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b32 : Box := ⟨-5837659051455054079400893637127981255153618930270212115659510895508123484497485371836,-5837659051455054079400893637127981255153618930270212115659510895508123484497485371834⟩
def b33 : Box := ⟨20286218180458727981753164669145621696763194497993563901194729210000000000000000000000,20286218180458727981753164669145621696763194497993563901194729210000000000000000000000⟩
def b34 : Box := ⟨-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595840,-1296415113184642143933817958923473584420477765779017673288768380389242304466983438595600⟩
def b35 : Box := ⟨-326908906881483028446450043679166950288602660095131878476932610148454915131859180822816,-326908906881483028446450043679166950288602660095131878476932610148454915131859180822704⟩
def b36 : Box := ⟨326908906881483028446450043679166950288602660095131878476932610148454915131859180822704,326908906881483028446450043679166950288602660095131878476932610148454915131859180822816⟩
def b37 : Box := ⟨-969506206303159115487367915244306634131875105683885794811835770240787389335124257773136,-969506206303159115487367915244306634131875105683885794811835770240787389335124257772784⟩
def b38 : Box := ⟨-196676144283747166653471780386519641852395431429765988605768564420293240275697610475553,-196676144283747166653471780386519641852395431429765988605768564420293240275697610475481⟩
def b39 : Box := ⟨9136958199858254685016544952090755179503492052581591935660464405827360406062544413265,9136958199858254685016544952090755179503492052581591935660464405827360406062544413266⟩
def b40 : Box := ⟨3241037782961605359834544897308683961051194414447544183221920950973105761167458596489000,3241037782961605359834544897308683961051194414447544183221920950973105761167458596489600⟩
def b41 : Box := ⟨490363360322224542669675065518750425432903990142697817715398915222682372697788771234056,490363360322224542669675065518750425432903990142697817715398915222682372697788771234224⟩
def b42 : Box := ⟨-490363360322224542669675065518750425432903990142697817715398915222682372697788771234224,-490363360322224542669675065518750425432903990142697817715398915222682372697788771234056⟩
def b43 : Box := ⟨2750674422639380817164869831789933535618290424304846365506522035750423388469669825254776,2750674422639380817164869831789933535618290424304846365506522035750423388469669825255544⟩
def b44 : Box := ⟨251327972210752609878633057727114962343934845365009307271045747564911637883781849374572,251327972210752609878633057727114962343934845365009307271045747564911637883781849374671⟩
def b45 : Box := ⟨4115306480651742242464419461287545236422025918508872017602712162684332380471712524665,4115306480651742242464419461287545236422025918508872017602712162684332380471712524666⟩
def b46 : Box := ⟨-3565141561257765895817999387039552357156313855892298601544113046070416337284204456138560,-3565141561257765895817999387039552357156313855892298601544113046070416337284204456137900⟩
def b47 : Box := ⟨-245181680161112271334837532759375212716451995071348908857699457611341186348894385617112,-245181680161112271334837532759375212716451995071348908857699457611341186348894385617028⟩
def b48 : Box := ⟨245181680161112271334837532759375212716451995071348908857699457611341186348894385617028,245181680161112271334837532759375212716451995071348908857699457611341186348894385617112⟩
def b49 : Box := ⟨-3319959881096653624483161854280177144439861860820949692686413588459075150935310070521532,-3319959881096653624483161854280177144439861860820949692686413588459075150935310070520788⟩
def b50 : Box := ⟨-136626524141808462649488830612012813503264441898509531348828632601602922482840459122303,-136626524141808462649488830612012813503264441898509531348828632601602922482840459122239⟩
def b51 : Box := ⟨1853543275480559780086368135653257549429171652745512432867149138197829092821244877181,1853543275480559780086368135653257549429171652745512432867149138197829092821244877183⟩
def b52 : Box := ⟨1426056624503106358327199754815820942862525542356919440617645218428166534913681782455160,1426056624503106358327199754815820942862525542356919440617645218428166534913681782455424⟩
def b53 : Box := ⟨26432576668022384649490426079891449081828359649425302774209957178734947338665460196852,26432576668022384649490426079891449081828359649425302774209957178734947338665460196886⟩
def b54 : Box := ⟨-110193947473786077999998404532121364421436082249084228574618675422867975144174998925451,-110193947473786077999998404532121364421436082249084228574618675422867975144174998925353⟩
def b55 : Box := ⟨141134024736966531878634653194993597922498763115925078696427072142043662739606850449121,141134024736966531878634653194993597922498763115925078696427072142043662739606850449318⟩
def b56 : Box := ⟨-55542119546780634774837127191526043929896668313840909909341492278249577536090760026432,-55542119546780634774837127191526043929896668313840909909341492278249577536090760026163⟩
def b57 : Box := ⟨378321043975171925756343887934054893265380408442533722204014457825932056097183872072040,378321043975171925756343887934054893265380408442533722204014457825932056097183872072527⟩
def b58 : Box := ⟨-210127526515318527192415939224317887729814896375926977678273519303269824380729842205305,-210127526515318527192415939224317887729814896375926977678273519303269824380729842204016⟩
def b59 : Box := ⟨533939715789069176889089399546736271940284505356982682979050425723747512942599831791742,533939715789069176889089399546736271940284505356982682979050425723747512942599831793175⟩
def b60 : Box := ⟨-416886892480280081525441257815110644221404749280753760324593555302800613940991042005555,-416886892480280081525441257815110644221404749280753760324593555302800613940991042004647⟩
def b61 : Box := ⟨-369142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-369142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b62 : Box := ⟨-176244465196834045158198525367504695943287371802549876287803349069858626414192344216309,-176244465196834045158198525367504695943287371802549876287803349069858626410849622492909⟩
def b63 : Box := ⟨357695250592235131730890874179231575996997133554432806691247076653888886528407487575433,357695250592235131730890874179231575996997133554432806691247076653888886531750209300266⟩
def b64 : Box := ⟨170779002730056198679850427039684111789181241863673043752503864797147912845450811654730,170779002730056198679850427039684111789181241863673043752503864797147912849914875622927⟩
def b65 : Box := ⟨-39348523785262328512565512184633775940633654512253933925769654506121911535279030550575,-39348523785262328512565512184633775940633654512253933925769654506121911530814966581089⟩
def b66 : Box := ⟨600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,600000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b67 : Box := ⟨200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b68 : Box := ⟨50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b69 : Box := ⟨300000000000000000000000000000000000000000000000000000000000000000000000000000000000000,300000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b70 : Box := ⟨354831863300396277026143217243158077656607650903999824167025108077920013386162842929857,354831863300396277026143217243158077656607650903999824167025108078236768181247409493442⟩
def b71 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b72 : Box := ⟨-180772805182086138856750634149129908278065287215855593147318814153106421357274288849209,-180772805182086138856750634149129908278065287215855593147318814153022343448612970411018⟩
def b73 : Box := ⟨-641439512967991565412884835649704822406053862086611783506388760230670283255211666084465,-641439512967991565412884835649704822406053862086611783506388760229799341516661564927350⟩
def b74 : Box := ⟨411630187317501354100173120974345585117438467045563233554908759256892937754593938303141,411630187317501354100173120974345585117438467045563233554908759256977015662453427327396⟩
def b75 : Box := ⟨-161970402163946897133464326115469337459113686874739857853097469361162789376585462917701,-161970402163946897133464326115469337459113686874739857853097469361129705942637786054718⟩
def b76 : Box := ⟨161970402163946897133464326115469337459113686874739857853097469361129705942637786054718,161970402163946897133464326115469337459113686874739857853097469361162789376585462917701⟩
def b77 : Box := ⟨-479469110804044668279420509534235484946940175211871925653291290869540577312573880029747,-479469110804044668279420509534235484946940175211871925653291290868636552140076102009649⟩
def b78 : Box := ⟨1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b79 : Box := ⟨-5753629329648536019353046114410825819363282102542463107839495490434486927750886560356964,-5753629329648536019353046114410825819363282102542463107839495490423638625680913224115788⟩
def b80 : Box := ⟨-668396116236776124535474520830094459731671855292817487042275188306890583811424057306280,-668396116236776124535474520830094459731671855292817487042275188305995578190178611610108⟩
def b81 : Box := ⟨-1738033409359524406580236750550764500527683751386538018110239986454425211157209678930,-1738033409359524406580236750550764500527683751386538018110239986451148199317868701585⟩
def b82 : Box := ⟨11616947807056689759467612049655471487608758470268447212402721135934898615259460986156,11616947807056689759467612049655471487608758470268447212402721135972357531835127032100⟩
def b83 : Box := ⟨25000000000000000000000000000000000000000000000000000000000000000000000000000000000000,25000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b84 : Box := ⟨-11616947807056689759467612049655471487608758470268447212402721135972357531835127032100,-11616947807056689759467612049655471487608758470268447212402721135934898615259460986156⟩
def b85 : Box := ⟨13383052192943310240532387950344528512391241529731552787597278864027642468164872967900,13383052192943310240532387950344528512391241529731552787597278864065101384740539013844⟩
def b86 : Box := ⟨-775387012794595598372818056910768411638761546822620774503522336380563982688731243969505,-775387012794595598372818056910768411638761546822620774503522336380059515241574309823974⟩
def b87 : Box := ⟨305103343157316503437581606383358747837322262645723189900134224700377640233900584359780,305103343157316503437581606383358747837322262645723189900134224700576140761947808522500⟩
def b88 : Box := ⟨-5302798037146997241558607309263348075645275528618909519098740901359267002382273818884,-5302798037146997241558607309263348075645275528618909519098740901345818724209567598301⟩
def b89 : Box := ⟨5302798037146997241558607309263348075645275528618909519098740901345818724209567598301,5302798037146997241558607309263348075645275528618909519098740901359267002382273818884⟩
def b90 : Box := ⟨24293650728503866985983136908225679737908192579772855116993903133163966525476767126331,24293650728503866985983136908225679737908192579772855116993903133168928647766273255268⟩
def b91 : Box := ⟨86201613543640565595566049670470055682133399917386017766689272050879810579617043875329,86201613543640565595566049670470055682133399917386017766689272050974369074179775492784⟩
def b92 : Box := ⟨-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,-200000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b93 : Box := ⟨376739625364997291799653758051308829765123065908873532890182481486045968675093145345208,376739625364997291799653758051308829765123065908873532890182481486214124490812123393718⟩
def b94 : Box := ⟨800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,800000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b95 : Box := ⟨-1506958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-1506958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b96 : Box := ⟨-906958501459989167198615032205235319060492263635494131560729925944856497963248493574872,-906958501459989167198615032205235319060492263635494131560729925944183874700372581380832⟩
def b97 : Box := ⟨50419260694096681527145571714181241537039727930061582502596283404067763353792281272174,50419260694096681527145571714181241537039727930061582502596283404231390316348372809267⟩
def b98 : Box := ⟨-48094177613158125877848271094787806356999231723523636186304535713206771504468676536070,-48094177613158125877848271094787806356999231723523636186304535713049133349100151424753⟩
def b99 : Box := ⟨2325083080938555649297300619393435180040496206537946316291747690860991849323604736104,2325083080938555649297300619393435180040496206537946316291747691182256967248221384514⟩
def b100 : Box := ⟨-121378729618726864665387959154657795073811462541857013284801460432534952956950257154001,-121378729618726864665387959154657795073811462541857013284801460432105198606179887281299⟩
def b101 : Box := ⟨-188369812682498645899826879025654414882561532954436766445091240743107062245406061696859,-188369812682498645899826879025654414882561532954436766445091240743022984337546572672604⟩
def b102 : Box := ⟨188369812682498645899826879025654414882561532954436766445091240743022984337546572672604,188369812682498645899826879025654414882561532954436766445091240743107062245406061696859⟩
def b103 : Box := ⟨-186044729601560090250529578406260979702521036747898820128799493052246070396082456960755,-186044729601560090250529578406260979702521036747898820128799493051840727370298351288090⟩
def b104 : Box := ⟨66991083063771781234438919870996619808750070412579753160289780310488031380596315518603,66991083063771781234438919870996619808750070412579753160289780311001863639226174415560⟩
def b105 : Box := ⟨-376739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-376739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b106 : Box := ⟨-76739625364997291799653758051308829765123065908873532890182481486214124490812123393718,-76739625364997291799653758051308829765123065908873532890182481486045968675093145345208⟩
def b107 : Box := ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b108 : Box := ⟨-767396253649972917996537580513088297651230659088735328901824814862141244908121233937180,-767396253649972917996537580513088297651230659088735328901824814860459686750931453452080⟩
def b109 : Box := ⟨-13031077428951366770441686684327916849623866102506892292100895579437733486706869939263,-13031077428951366770441686684327916849623866102506892292100895579409179119333557735376⟩
def b110 : Box := ⟨24243632766862498992080519439931354013860790420550884839362005201635653887633418161321,24243632766862498992080519439931354013860790420550884839362005201741598346745314060685⟩
def b111 : Box := ⟨-8729659904533226333302223178637729157114351178847347687689915417186494803126288987948,-8729659904533226333302223178637729157114351178847347687689915417100408043683912306744⟩
def b112 : Box := ⟨-20621043660287937690071008917808183883307657414881683707767299837799687012635237168173,-20621043660287937690071008917808183883307657414881683707758483630168519856325471644143⟩
def b113 : Box := ⟨10623327157157347945437594743615368299920062728612061392013548841877394158096197480413,10623327157157347945437594743615368299920062728612061392014728719575846006707234134667⟩
def b114 : Box := ⟨15926125194304345186996202052878716375565338257230970911112289743223212882305765078714,15926125194304345186996202052878716375565338257230970911113469620935113009089507953551⟩
def b115 : Box := ⟨627899120344495134753240208105920519449506444236167165639415709869332816625394291321500,627899120344495134753240208105920519449506444236167165639462227410064011751344242540657⟩
def b116 : Box := ⟨-129479351748802242367137620281651328574313624270088579733191598991539510740969457170233,-129479351748802242367137620281651328574313624270088579733126649698991795942718109554574⟩
def b117 : Box := ⟨-29479351748802242367137620281651328574313624270088579733191598991539510740969457170233,-29479351748802242367137620281651328574313624270088579733126649698991795942718109554574⟩
def b118 : Box := ⟨-13383052192943310240532387950344528512391241529731552787597278864065101384740539013844,-13383052192943310240532387950344528512391241529731552787597278864027642468164872967900⟩
def b119 : Box := ⟨-8080254155796312998973780641081180436745966001112643268498537962719282660530971415543,-8080254155796312998973780641081180436745966001112643268498537962668375465782599149016⟩
def b120 : Box := ⟨-7146865780031273554767400448328571274844699074876633969666052375749015500955354152766,-7146865780031273554767400448328571274844699074876633969650306307747840593188710418696⟩
def b121 : Box := ⟨2573447149731503818588316312520175364574101980052863486235856861378022635730007050015,2573447149731503818588316312520175364574101980052863486241526713753216299897550799350⟩
def b122 : Box := ⟨7146865780031273554767400448328571274844699074876633969650306307747840593188710418696,7146865780031273554767400448328571274844699074876633969666052375749015500955354152766⟩
def b123 : Box := ⟨-2573447149731503818588316312520175364574101980052863486241526713753216299897550799350,-2573447149731503818588316312520175364574101980052863486235856861378022635730007050015⟩
def b124 : Box := ⟨-933388375765039444206380192752609161901266926236009298848231654971442067342260996847,-933388375765039444206380192752609161901266926236009298832485586919359964827244996250⟩
def b125 : Box := ⟨10809605043211806421944071637824353147817139549678689301355752150274426168267322168550,10809605043211806421944071637824353147817139549678689301361422002687078749010531963829⟩
def b126 : Box := ⟨933388375765039444206380192752609161901266926236009298832485586919359964827244996250,933388375765039444206380192752609161901266926236009298848231654971442067342260996847⟩
def b127 : Box := ⟨925103179998216444133914996572850774218308084921336558211652140365022698091513685774689,925103179998216444133914996572850774218308084921336558212137375345958410554352984095651⟩
def b128 : Box := ⟨8634805545936081723478236030552147421550433501455958797390312399359522243522010387986,8634805545936081723478236030552147421550433501455958797540508902541216635531676455018⟩
def b129 : Box := ⟨-79378956339712062309928991082191816116692342585118316292241516369831480143674528355857,-79378956339712062309928991082191816116692342585118316292232700162200312987364762831827⟩
def b130 : Box := ⟨-70744150793775980586450755051639668695141909083662357494851203970471957900152517967871,-70744150793775980586450755051639668695141909083662357494692191259659096351833086376809⟩
def b131 : Box := ⟨18685850230090307482090995259607876588036517058350462306696019765373461192374440566201,18685850230090307482090995259607876588036517058350462306696019765424368387122812832728⟩
def b132 : Box := ⟨535164302232110455022117220011914829550720413811847435113193504255045917401829338262412,535164302232110455022117220011914829550720413811847435113193504256503903686672590734459⟩
def b133 : Box := ⟨62169757672303390910201475555401320426586449699560795910233013708838523879352161512464,62169757672303390910201475555401320426586449699560795910233013709208364134612318591160⟩
def b134 : Box := ⟨-24462881884926251130229492476632491642805602896476623916998423540350594221234326742158,-24462881884926251130229492476632491642805602896476623916998423540205067537650511171811⟩
def b135 : Box := ⟨222378270498530941122064066692263588947434983408224137236334678138263209341987326973019,222378270498530941122064066692263588947434983408224137236334678139586110371909269904976⟩
def b136 : Box := ⟨-229495070991609286940427953507367455391943822943092433339701428996887625262622192190719,-229495070991609286940427953507367455391943822943092433339701428995522387261939290213635⟩
def b137 : Box := ⟨308579884042171506717630116362733644629568383325610155003023950189143019921604370848348,308579884042171506717630116362733644629568383325610155003023950190560479446089045397760⟩
def b138 : Box := ⟨-417864883674107932840254832533021870274505355897529199784792669739994687508028253887578,-417864883674107932840254832533021870274505355897529199784792669738545371599485862886239⟩
def b139 : Box := ⟨162169757672303390910201475555401320426586449699560795910233013708838523879352161512464,162169757672303390910201475555401320426586449699560795910233013709208364134612318591160⟩
def b140 : Box := ⟨-630563142228429863087511246546246000000000000000000000000000000000000000000000000000000,-630563142228429863087511246546246000000000000000000000000000000000000000000000000000000⟩
def b141 : Box := ⟨1136028218105688766978177221472154815018738891887639578466904835760000000000000000000000,1136028218105688766978177221472154815018738891887639578466904835760000000000000000000000⟩
def b142 : Box := ⟨-767504488788093393541389775975623435078293332416853722595479010089498274109253730714344,-767504488788093393541389775975623435078293332416853722595479010089498274109253730714260⟩
def b143 : Box := ⟨172842872187373174183505617374076899929725088577372624739313910832741959979811926035930,172842872187373174183505617374076899929725088577372624739313910832741959979811926035972⟩
def b144 : Box := ⟨39348523785262328512565512184633775940633654512253933925769654506121911530814966581089,39348523785262328512565512184633775940633654512253933925769654506121911535279030550575⟩
def b145 : Box := ⟨-357695250592235131730890874179231575996997133554432806691247076653888886531750209300266,-357695250592235131730890874179231575996997133554432806691247076653888886528407487575433⟩
def b146 : Box := ⟨369142617864584784756577513174784323160626820170292359592410054896129405694019032107877,369142617864584784756577513174784323160626820170292359592410054896129405694820861521813⟩
def b147 : Box := ⟨-397043774377497460243456386363865351937630788066686740617016731160010798067029239850841,-397043774377497460243456386363865351937630788066686740617016731160010798059222454156522⟩
def b148 : Box := ⟨726837868456819916487468387354015899157623953724725166283657131550018292222426519683310,726837868456819916487468387354015899157623953724725166283657131550018292226571070822079⟩
def b149 : Box := ⟨-469142617864584784756577513174784323160626820170292359592410054896129405694820861521813,-469142617864584784756577513174784323160626820170292359592410054896129405694019032107877⟩
def b150 : Box := ⟨63811405670188579642795004661266267583439257408730557842768078046326979068465477752900,63811405670188579642795004661266267583439257408730557842768078046472505756513357292733⟩
def b151 : Box := ⟨-63811405670188579642795004661266267583439257408730557842768078046472505756513357292733,-63811405670188579642795004661266267583439257408730557842768078046326979068465477752900⟩
def b152 : Box := ⟨-643884926760954652495749945532761432527871374371387501770349832839947502660172836497975,-643884926760954652495749945532761432527871374371387501770349832838479074938860292301353⟩
def b153 : Box := ⟨643884926760954652495749945532761432527871374371387501770349832838479074938860292301353,643884926760954652495749945532761432527871374371387501770349832839947502660172836497975⟩
def b154 : Box := ⟨619422044876028401365520453056128940885065771474910877853351409298128480717625965559195,619422044876028401365520453056128940885065771474910877853351409299742435122522325326164⟩
def b155 : Box := ⟨1178711209946960144549960407553646943497002760076041736859693238683803888826353136869965,1178711209946960144549960407553646943497002760076041736859693238686492027861102532917774⟩
def b156 : Box := ⟨-1178711209946960144549960407553646943497002760076041736859693238686492027861102532917774,-1178711209946960144549960407553646943497002760076041736859693238683803888826353136869965⟩
def b157 : Box := ⟨-870131325904788637832330291190913298867434376750431581856669288497349007939498162069426,-870131325904788637832330291190913298867434376750431581856669288493243409380264091472205⟩
def b158 : Box := ⟨-760807446528497462607206942237553098979157092812945588842344497602225395092055372303692,-760807446528497462607206942237553098979157092812945588842344497600490316835310483833976⟩
def b159 : Box := ⟨760807446528497462607206942237553098979157092812945588842344497600490316835310483833976,760807446528497462607206942237553098979157092812945588842344497602225395092055372303692⟩
def b160 : Box := ⟨342942562854389529766952109704531228704651736915416389057551827860495629327282229946398,342942562854389529766952109704531228704651736915416389057551827863680023492569509417453⟩
def b161 : Box := ⟨134942835914547675160988772716005124709959130553746846755785811184915942289216139323551,134942835914547675160988772716005124709959130553746846755785811186168954400069885658063⟩
def b162 : Box := ⟨-134942835914547675160988772716005124709959130553746846755785811186168954400069885658063,-134942835914547675160988772716005124709959130553746846755785811184915942289216139323551⟩
def b163 : Box := ⟨-1361632095503989778516699605348603527815610427811253469153667322471859531475876163775889,-1361632095503989778516699605348603527815610427811253469153667322459216092664189953387337⟩
def b164 : Box := ⟨1361632095503989778516699605348603527815610427811253469153667322459216092664189953387337,1361632095503989778516699605348603527815610427811253469153667322471859531475876163775889⟩
def b165 : Box := ⟨1297820689833801198873904600687337260232171170402522911310899244412743586907676596094604,1297820689833801198873904600687337260232171170402522911310899244425532552407410686022989⟩
def b166 : Box := ⟨2492636413882034731804746115648446502358575198164825830506541924583002333674371335451323,2492636413882034731804746115648446502358575198164825830506541924606147716362822170294544⟩
def b167 : Box := ⟨-2492636413882034731804746115648446502358575198164825830506541924606147716362822170294544,-2492636413882034731804746115648446502358575198164825830506541924583002333674371335451323⟩
def b168 : Box := ⟨-1873214369006006330439225662592317561473509426689914952653190515308019235645196204735349,-1873214369006006330439225662592317561473509426689914952653190515283259898551849010125159⟩
def b169 : Box := ⟨-1608889717146982158215987392720379327957575637822735597166212241184137162779585401594171,-1608889717146982158215987392720379327957575637822735597166212241169197812626679751333936⟩
def b170 : Box := ⟨1608889717146982158215987392720379327957575637822735597166212241169197812626679751333936,1608889717146982158215987392720379327957575637822735597166212241184137162779585401594171⟩
def b171 : Box := ⟨738758391242193520383657101529466029090141261072304015309542952671848804687181589264510,738758391242193520383657101529466029090141261072304015309542952690893753399321310121966⟩
def b172 : Box := ⟨290690521293555848223090691143825469855387200673913871641212149795778402120056451541425,290690521293555848223090691143825469855387200673913871641212149803272308326922408281127⟩
def b173 : Box := ⟨-290690521293555848223090691143825469855387200673913871641212149803272308326922408281127,-290690521293555848223090691143825469855387200673913871641212149795778402120056451541425⟩
def b174 : Box := ⟨-2933194200118484797989428906142562129445201889043008266548000018799210449763641120781339,-2933194200118484797989428906142562129445201889043008266548000018723593666511029694839756⟩
def b175 : Box := ⟨2933194200118484797989428906142562129445201889043008266548000018723593666511029694839756,2933194200118484797989428906142562129445201889043008266548000018799210449763641120781339⟩
def b176 : Box := ⟨2798251364203937122828440133426557004735242758489261419792214207537424712110959809181693,2798251364203937122828440133426557004735242758489261419792214207614294507474424981457788⟩
def b177 : Box := ⟨5369575743950653565907472109792223705149162297196078845344698197620018806794559083147354,5369575743950653565907472109792223705149162297196078845344698197758444706093188225527697⟩
def b178 : Box := ⟨-5369575743950653565907472109792223705149162297196078845344698197758444706093188225527697,-5369575743950653565907472109792223705149162297196078845344698197620018806794559083147354⟩
def b179 : Box := ⟨-4071755054116852367033567509104886444916991126793555934033798953345701119185511629433093,-4071755054116852367033567509104886444916991126793555934033798953194486254387148397124365⟩
def b180 : Box := ⟨-3465830456367918136524790996322953074649488869899288465747453281453400318055790823149451,-3465830456367918136524790996322953074649488869899288465747453281364052347090767429113532⟩
def b181 : Box := ⟨3465830456367918136524790996322953074649488869899288465747453281364052347090767429113532,3465830456367918136524790996322953074649488869899288465747453281453400318055790823149451⟩
def b182 : Box := ⟨1592616087361911806085565333730635513175979443209373513094262766056033111445571224378183,1592616087361911806085565333730635513175979443209373513094262766170140419503941813024292⟩
def b183 : Box := ⟨-23931180605736140099239717896679338131040128214961093000068349558469974204227910462459,-23931180605736140099239717896679338131040128214961093000068349558386971678490082764066⟩
def b184 : Box := ⟨208232699109361504869205703302106530733363917989755733773510896902057250815435333851768,208232699109361504869205703302106530733363917989755733773510896903761999999329163748625⟩
def b185 : Box := ⟨448282313779428000350117653480993357392534186084971793285797983313458828649694513222878,448282313779428000350117653480993357392534186084971793285797983320938845565045348334122⟩
def b186 : Box := ⟨974419055823893249392194547742518505798853985667846054034796589830086412888294678597531,974419055823893249392194547742518505798853985667846054034796589869653574822685346576192⟩
def b187 : Box := ⟨642564221449551631559256205482403870455965087134175434394005229940885917430947158777729,642564221449551631559256205482403870455965087134175434394005229949098044712433762895709⟩
def b188 : Box := ⟨-642564221449551631559256205482403870455965087134175434394005229949098044712433762895709,-642564221449551631559256205482403870455965087134175434394005229940885917430947158777729⟩
def b189 : Box := ⟨-23142176573523230193735752426274929570899315659264556540653820650969563994807797336514,-23142176573523230193735752426274929570899315659264556540653820641143482308424833451565⟩
def b190 : Box := ⟨1383309044042122345413351844917365069585290485087973075559955711442639525100665491035013,1383309044042122345413351844917365069585290485087973075559955711472075572977636688878349⟩
def b191 : Box := ⟨-1383309044042122345413351844917365069585290485087973075559955711472075572977636688878349,-1383309044042122345413351844917365069585290485087973075559955711442639525100665491035013⟩
def b192 : Box := ⟨-85488354208321146539447244230027809353119314685450164249056467059331986069960092783745,-85488354208321146539447244230027809353119314685450164249056467017106972693254805012024⟩
def b193 : Box := ⟨3006861192546192230842905735748868147589957489195075560309624998457835554713460895134828,3006861192546192230842905735748868147589957489195075560309624998593743852844551255542645⟩
def b194 : Box := ⟨-3006861192546192230842905735748868147589957489195075560309624998593743852844551255542645,-3006861192546192230842905735748868147589957489195075560309624998457835554713460895134828⟩
def b195 : Box := ⟨-208609828342255108014465602322311142854714730705814140517410791056319140733591446360952,-208609828342255108014465602322311142854714730705814140517410790843541047239035913677040⟩
def b196 : Box := ⟨-50939719228916982651726539140766589230783632635770989430536774559781599641950974457073,-50939719228916982651726539140766589230783632635770989430536774559061534721509863378387⟩
def b197 : Box := ⟨50939719228916982651726539140766589230783632635770989430536774559061534721509863378387,50939719228916982651726539140766589230783632635770989430536774559781599641950974457073⟩
def b198 : Box := ⟨-12871686441271596991068465520499678352655624772959568412231303487410971035003493914346,-12871686441271596991068465520499678352655624772959568412231303486545379426514503295827⟩
def b199 : Box := ⟨-109662772930875948014473259771065034797990050878069056587381329430543551958894346710818,-109662772930875948014473259771065034797990050878069056587381329428061353871583572459887⟩
def b200 : Box := ⟨109662772930875948014473259771065034797990050878069056587381329428061353871583572459887,109662772930875948014473259771065034797990050878069056587381329430543551958894346710818⟩
def b201 : Box := ⟨-25280062983671727146515512944940089911969079675677790168404481758107600528486313198176,-25280062983671727146515512944940089911969079675677790168404481754372390330321792612733⟩
def b202 : Box := ⟨-238370982690412596166802460586218404562297197687269078422251607960934143016699579630673,-238370982690412596166802460586218404562297197687269078422251607949836835191322849327687⟩
def b203 : Box := ⟨238370982690412596166802460586218404562297197687269078422251607949836835191322849327687,238370982690412596166802460586218404562297197687269078422251607960934143016699579630673⟩
def b204 : Box := ⟨-52319538603143252056288230557607065293090002986644793218960541853435473135599558953440,-52319538603143252056288230557607065293090002986644793218960541834844259103356871910752⟩
def b205 : Box := ⟨337690463540148213794008361348099586959852383360987935926923900652441473454750292333527,337690463540148213794008361348099586959852383360987935926923900655976189421112663410459⟩
def b206 : Box := ⟨-337690463540148213794008361348099586959852383360987935926923900655976189421112663410459,-337690463540148213794008361348099586959852383360987935926923900652441473454750292333527⟩
def b207 : Box := ⟨5252099314241315972943748356431641744799353554428453130627927204519439906169566535939,5252099314241315972943748356431641744799353554428453130627927211238550037819217083926⟩
def b208 : Box := ⟨726978341943893100547548751501529617930358228737004884679074455196439118785250353934388,726978341943893100547548751501529617930358228737004884679074455210227372544290081120200⟩
def b209 : Box := ⟨-726978341943893100547548751501529617930358228737004884679074455210227372544290081120200,-726978341943893100547548751501529617930358228737004884679074455196439118785250353934388⟩
def b210 : Box := ⟨11780049298300419836108350027936411159783032335299130630468497461621432142891508144310,11780049298300419836108350027936411159783032335299130630468497494454634614070956187578⟩
def b211 : Box := ⟨1580213021542354384457929244888255647329515749577653445371951137289863420265663079810823,1580213021542354384457929244888255647329515749577653445371951137357633184815834996168702⟩
def b212 : Box := ⟨-1580213021542354384457929244888255647329515749577653445371951137357633184815834996168702,-1580213021542354384457929244888255647329515749577653445371951137289863420265663079810823⟩
def b213 : Box := ⟨12403065819557421627636088842379865846463693631720067722311628698399926629736228209481,12403065819557421627636088842379865846463693631720067722311628880276999238278733213469⟩
def b214 : Box := ⟨-432111472671110633239175981003647800920969891582369396007254475286255323301436569579986,-432111472671110633239175981003647800920969891582369396007254475102782406888408118470153⟩
def b215 : Box := ⟨369404986331871888072096342741175559296616796245391167035797762760849381405478477445071,369404986331871888072096342741175559296616796245391167035797763100156485202639903661499⟩
def b216 : Box := ⟨901427001386394485223363552406933062477765873301471678345873013939284284080334918681383,901427001386394485223363552406933062477765873301471678345873015241465373384919331162822⟩
def b217 : Box := ⟨769221973683424781869204017998079162542148478310056620529765295477896761194029311755065,769221973683424781869204017998079162542148478310056620529765296190742530190417089681952⟩
def b218 : Box := ⟨-769221973683424781869204017998079162542148478310056620529765296190742530190417089681952,-769221973683424781869204017998079162542148478310056620529765295477896761194029311755065⟩
def b219 : Box := ⟨-320939659903996781519086364517085805149614292225084827243967312877283701540722576459074,-320939659903996781519086364517085805149614292225084827243967312156957915628983963420943⟩
def b220 : Box := ⟨1877065775487470789381282871328264092042055282824473965002554975727094381959890297179352,1877065775487470789381282871328264092042055282824473965002554978454028280960044768105190⟩
def b221 : Box := ⟨-1877065775487470789381282871328264092042055282824473965002554978454028280960044768105190,-1877065775487470789381282871328264092042055282824473965002554975727094381959890297179352⟩
def b222 : Box := ⟨-902646719663577539989088323585745586243201297156627910967758388623941868071750089507659,-902646719663577539989088323585745586243201297156627910967758385857440807137204950603160⟩
def b223 : Box := ⟨-47548651539060749906200961621695365531727830911091967387761023952090662977890850468236,-47548651539060749906200961621695365531727830911091967387761023905218577941131693322691⟩
def b224 : Box := ⟨47548651539060749906200961621695365531727830911091967387761023905218577941131693322691,47548651539060749906200961621695365531727830911091967387761023952090662977890850468236⟩
def b225 : Box := ⟨22268588555389022759685448676755275619758751235414177219356542147110977412645380124515,22268588555389022759685448676755275619758751235414177219356542197718272647569057855503⟩
def b226 : Box := ⟨-116028857115413669585711577332979564968704617691409191433319412790671908553313336569901,-116028857115413669585711577332979564968704617691409191433319412615256565359837791112869⟩
def b227 : Box := ⟨116028857115413669585711577332979564968704617691409191433319412615256565359837791112869,116028857115413669585711577332979564968704617691409191433319412790671908553313336569901⟩
def b228 : Box := ⟨63709318512270417529423346775372499675614614704764398214358870761821092224238232159429,63709318512270417529423346775372499675614614704764398214358870955827649449956464659149⟩
def b229 : Box := ⟨19401516753909470433662897122107873471700867889311888133248183294829660031239142399722,19401516753909470433662897122107873471700867889311888133248183337471133966385738687693⟩
def b230 : Box := ⟨-19401516753909470433662897122107873471700867889311888133248183337471133966385738687693,-19401516753909470433662897122107873471700867889311888133248183294829660031239142399722⟩
def b231 : Box := ⟨-7621467455609050597554547094171462311917835554012757502779685875849701823494230543383,-7621467455609050597554547094171462311917835554012757502779685800375025417168186212144⟩
def b232 : Box := ⟨47343841358200882586523342341476848389265335313941834909432043457106011668662089797629,47343841358200882586523342341476848389265335313941834909432043586065728709787133827741⟩
def b233 : Box := ⟨-47343841358200882586523342341476848389265335313941834909432043586065728709787133827741,-47343841358200882586523342341476848389265335313941834909432043457106011668662089797629⟩
def b234 : Box := ⟨-34940775538643460958887253499096982542801641682221767187120414887665802080050905618260,-34940775538643460958887253499096982542801641682221767187120414576829012430383356584160⟩
def b235 : Box := ⟨449063036713208708264496451480345958753716856927288106167014658103745259816765553349741,449063036713208708264496451480345958753716856927288106167014659124279885148331046325906⟩
def b236 : Box := ⟨286095000380491977092982227377368009450830198255743836784556378939449228623194618779773,286095000380491977092982227377368009450830198255743836784556380460836620904246547703321⟩
def b237 : Box := ⟨-918192321223489249331240634899584850514023094791970710800924381942707626883921758467291,-918192321223489249331240634899584850514023094791970710800924374999156044329857906211689⟩
def b238 : Box := ⟨918192321223489249331240634899584850514023094791970710800924374999156044329857906211689,918192321223489249331240634899584850514023094791970710800924381942707626883921758467291⟩
def b239 : Box := ⟨15545601559911709342152311313839264270821797635342799833165986375214176258107816704030,15545601559911709342152311313839264270821797635342799833165996085266819746716807864131⟩
def b240 : Box := ⟨-1441221382781932235141659645635473069765359252626009487360935857092582913859526701487867,-1441221382781932235141659645635473069765359252626009487360935850582565709674332692592759⟩
def b241 : Box := ⟨1441221382781932235141659645635473069765359252626009487360935850582565709674332692592759,1441221382781932235141659645635473069765359252626009487360935857092582913859526701487867⟩
def b242 : Box := ⟨1056849197051725214154064144132549112259329555588014191077471862604913016600099190385843,1056849197051725214154064144132549112259329555588014191077471869195734565010266502721211⟩
def b243 : Box := ⟨-1056849197051725214154064144132549112259329555588014191077471869195734565010266502721211,-1056849197051725214154064144132549112259329555588014191077471862604913016600099190385843⟩
def b244 : Box := ⟨-155422195665330728930700591725616049781563682286542512731598855256450280929931584039828,-155422195665330728930700591725616049781563682286542512731598847363447643215179859223021⟩
def b245 : Box := ⟨1658861249391917467489260871131951172344211501233729525789724430130553147975852766043255,1658861249391917467489260871131951172344211501233729525789724435424161725289114452899851⟩
def b246 : Box := ⟨-1658861249391917467489260871131951172344211501233729525789724435424161725289114452899851,-1658861249391917467489260871131951172344211501233729525789724430130553147975852766043255⟩
def b247 : Box := ⟨-21804637346123785512418765717701966680628115680516765812114918633793375049265430821345,-21804637346123785512418765717701966680628115680516765812114918301912054320972271930560⟩
def b248 : Box := ⟨21804637346123785512418765717701966680628115680516765812114918301912054320972271930560,21804637346123785512418765717701966680628115680516765812114918633793375049265430821345⟩
def b249 : Box := ⟨-13136138192519675446468487781395015862173526001705001375005496585753747759078633687700,-13136138192519675446468487781395015862173526001705001375005495943035637381117925762815⟩
def b250 : Box := ⟨-34225193198266924495102885205836562815159725462761186174113438792399660856136536748158,-34225193198266924495102885205836562815159725462761186174113438375691072693554119228201⟩
def b251 : Box := ⟨34225193198266924495102885205836562815159725462761186174113438375691072693554119228201,34225193198266924495102885205836562815159725462761186174113438792399660856136536748158⟩
def b252 : Box := ⟨-761258739322220471107897653663328588630726563695747560595356098813566624747714159586629,-761258739322220471107897653663328588630726563695747560595356061567096522560314893356367⟩
def b253 : Box := ⟨-260542274271721138026546169038575000336165247861329910335236365632005640124284680261232,-260542274271721138026546169038575000336165247861329910335236349712098743222020747745697⟩
def b254 : Box := ⟨-40502863853414125383978682528542184298086823107229861107440930870310702217666914816029,-40502863853414125383978682528542184298086823107229861107440903096673416989736429374626⟩
def b255 : Box := ⟨40502863853414125383978682528542184298086823107229861107440903096673416989736429374626,40502863853414125383978682528542184298086823107229861107440930870310702217666914816029⟩
def b256 : Box := ⟨1481724246635346360525638328164015254063446075733239348468376753679239126664069121967385,1481724246635346360525638328164015254063446075733239348468376787962893616077193616303896⟩
def b257 : Box := ⟨404940523309497069584505172712354258030688228502984413317678174169134259774499985156994,404940523309497069584505172712354258030688228502984413317678219476811687445370564970430⟩
def b258 : Box := ⟨-404940523309497069584505172712354258030688228502984413317678219476811687445370564970430,-404940523309497069584505172712354258030688228502984413317678174169134259774499985156994⟩
def b259 : Box := ⟨-2063801772701414537073766043844305430374899729736713939107402654900973412734485017870281,-2063801772701414537073766043844305430374899729736713939107402604299687407750352751200249⟩
def b260 : Box := ⟨-745398420569023040376539382192512990168330916673098571733760853830146414961839132577534,-745398420569023040376539382192512990168330916673098571733760804320231405363054328625009⟩
def b261 : Box := ⟨745398420569023040376539382192512990168330916673098571733760804320231405363054328625009,745398420569023040376539382192512990168330916673098571733760853830146414961839132577534⟩
def b262 : Box := ⟨1194461457282231748641035833672858948922047773600386677900775462423976665179819881974750,1194461457282231748641035833672858948922047773600386677900775512954426300110170178903440⟩
def b263 : Box := ⟨-9343206968744369961436691917160051317069651039722222392482634495869578515577956644985826,-9343206968744369961436691917160051317069651039722222392482634279689489496396396461564106⟩
def b264 : Box := ⟨-11407008741445784498510457961004356747444550769458936331590037150770551928312441662856107,-11407008741445784498510457961004356747444550769458936331590036883989176904146749212764355⟩
def b265 : Box := ⟨13013573307312077347196565307427968245071610399361297627037052394015784871615363600079843,13013573307312077347196565307427968245071610399361297627037052713088843912638032963935459⟩
def b266 : Box := ⟨14208034764594309095837601141100827193993658172961684304937827856439761536795183482054593,14208034764594309095837601141100827193993658172961684304937828226043270212748203142838899⟩
def b267 : Box := ⟨-7531833697746334993455351471698832577980117300196837496379295842172726810258525299033364,-7531833697746334993455351471698832577980117300196837496379295523546335810087542036538260⟩
def b268 : Box := ⟨-7792375972018056131481897640737407578316282548058167406714532207804732450382809979294596,-7792375972018056131481897640737407578316282548058167406714531873258434553309562784283957⟩
def b269 : Box := ⟨1642883551481178785822326952901472376763515650562052090704032197386248400314482405131735,1642883551481178785822326952901472376763515650562052090704032297771313569261920055387554⟩
def b270 : Box := ⟨16832805556291466303892847686448962279547969250359295407571078554353049819747556144758063,16832805556291466303892847686448962279547969250359295407571078943825039017338444700809871⟩
def b271 : Box := ⟨31040840320885775399730448827549789473541627423320979712508906410792811356542739626812656,31040840320885775399730448827549789473541627423320979712508907169868309230086647843648770⟩
def b272 : Box := ⟨-23445370503653496672753942459055210305321266790232350236894435831152218981724690431141636,-23445370503653496672753942459055210305321266790232350236894435256307331240740186205558381⟩
def b273 : Box := ⟨-31237746475671552804235840099792617883637549338290517643608968038956951432107500410436232,-31237746475671552804235840099792617883637549338290517643608967129565765794049748989842338⟩
def b274 : Box := ⟨13569419209122580150948156364813299939056970396799773078406481142750875465163179713662577,13569419209122580150948156364813299939056970396799773078406481716791042053654952900706025⟩
def b275 : Box := ⟨15212302760603758936770483317714772315820486047361825169110513340137123865477662118794312,15212302760603758936770483317714772315820486047361825169110514014562355622916872956093579⟩
def b276 : Box := ⟨-2959833755821070039386975548049087417340479886900142478222924033340839719599545385644163,-2959833755821070039386975548049087417340479886900142478222923852486205074636105928021410⟩
def b277 : Box := ⟨-11372300104387843209613027608711096536409984958286647222193806749748860778795764811906429,-11372300104387843209613027608711096536409984958286647222193806486620273651949333361224237⟩
def b278 : Box := ⟨-42610046580059396013848867708503714420047534296577164865802774788705812210903265222342661,-42610046580059396013848867708503714420047534296577164865802773616186039445999082351066575⟩
def b279 : Box := ⟨15839771245171600837975515635154110970486730506063499616142430517000050493242319322757983,15839771245171600837975515635154110970486730506063499616142430905367191965996830209572127⟩
def b280 : Box := ⟨31052074005775359774745998952868883286307216553425324785252943857137174358719981441552295,31052074005775359774745998952868883286307216553425324785252944919929547588913703165665706⟩
def b281 : Box := ⟨-9167545301484803330620307014811219841994035062235228011609396410881397411783154973616216,-9167545301484803330620307014811219841994035062235228011609396023057928258885965470920791⟩
def b282 : Box := ⟨-12127379057305873370007282562860307259334514949135370489832320444222237131382700359260379,-12127379057305873370007282562860307259334514949135370489832319875544133333522071398942201⟩
def b283 : Box := ⟨1999673650226045500116338869936215966983936537577808371973690380369136376515944273707657,1999673650226045500116338869936215966983936537577808371973690502555136421126087441796711⟩
def b284 : Box := ⟨2561054745781249770247271490911422661173002832003878920000393600002519163271797596449291,2561054745781249770247271490911422661173002832003878920000393659259372273568749560315914⟩
def b285 : Box := ⟨33613128751556609544993270443780305947480219385429203705253337457139693521991779038001586,33613128751556609544993270443780305947480219385429203705253338579188919862482452725981620⟩
def b286 : Box := ⟨-3567134260191047760869900134126672877998314775768329438920902340020904038764435820640814,-3567134260191047760869900134126672877998314775768329438920902252560187944002562701435995⟩
def b287 : Box := ⟨-15694513317496921130877182696986980137332829724903699928753222784243141170147136179901193,-15694513317496921130877182696986980137332829724903699928753222128104321277524634100378196⟩
def b288 : Box := ⟨2064541489937762846955262942414878391826488969063385901048504845771848021067634382858392,2064541489937762846955262942414878391826488969063385901048504933110128499275274445897594⟩
def b289 : Box := ⟨4064215140163808347071601812351094358810425506641194273022195226140984397583578656566049,4064215140163808347071601812351094358810425506641194273022195435665264920401361887694305⟩
def b290 : Box := ⟨-450328750113546228188985510644290931415112260165398894688666256559427229119053030408763,-450328750113546228188985510644290931415112260165398894688666229043002898957466136644057⟩
def b291 : Box := ⟨-177197715350303292817741066489713907157299317517763867238185669663045491900634601886414,-177197715350303292817741066489713907157299317517763867238185658835738719473189263925382⟩
def b292 : Box := ⟨177197715350303292817741066489713907157299317517763867238185658835738719473189263925382,177197715350303292817741066489713907157299317517763867238185669663045491900634601886414⟩
def b293 : Box := ⟨-42432848864709092721031126642014000512890234979059400998564589129870073491430075958417279,-42432848864709092721031126642014000512890234979059400998564587946522993954098447749180161⟩
def b294 : Box := ⟨1788002266557832824060938152898489567145747489805642300117838081926398745106456194138580,1788002266557832824060938152898489567145747489805642300117838191178648479343200292045107⟩
def b295 : Box := ⟨-1788002266557832824060938152898489567145747489805642300117838191178648479343200292045107,-1788002266557832824060938152898489567145747489805642300117838081926398745106456194138580⟩
def b296 : Box := ⟨31825126484998776720932332290881816380334471895623561405135499265961045042648578745956479,31825126484998776720932332290881816380334471895623561405135500497262521117375996531843040⟩
def b297 : Box := ⟨-3273159888373538404350999376599969041524312234872308159924986968807107438283129202635084,-3273159888373538404350999376599969041524312234872308159924986768807315361384199318305640⟩
def b298 : Box := ⟨3273159888373538404350999376599969041524312234872308159924986768807315361384199318305640,3273159888373538404350999376599969041524312234872308159924986968807107438283129202635084⟩
def b299 : Box := ⟨-12421353429123382726526183320387011095808517490031391768828236015435825808762936861595553,-12421353429123382726526183320387011095808517490031391768828235159297213839241504897743112⟩
def b300 : Box := ⟨2112684087279555101296787800835484312950976322749828621734000574759658234708398524736500,2112684087279555101296787800835484312950976322749828621734000703850931679959616542885155⟩
def b301 : Box := ⟨-2112684087279555101296787800835484312950976322749828621734000703850931679959616542885155,-2112684087279555101296787800835484312950976322749828621734000574759658234708398524736500⟩
def b302 : Box := ⟨1951531052884253245774814011515610045859449183891365651288194522290052717623962113680894,1951531052884253245774814011515610045859449183891365651288194860905606685692963362957805⟩
def b303 : Box := ⟨767898660520940739316622539373657500159478254407995564414513097179351127003611095315282,767898660520940739316622539373657500159478254407995564414513230419572920814156097723997⟩
def b304 : Box := ⟨-767898660520940739316622539373657500159478254407995564414513230419572920814156097723997,-767898660520940739316622539373657500159478254407995564414513097179351127003611095315282⟩
def b305 : Box := ⟨30272941660364834660413826288176131973382149168912984148094393180373238435728583529088659,30272941660364834660413826288176131973382149168912984148094394072688958103083036748333488⟩
def b306 : Box := ⟨-7748432550520555099242256815690549987399522779608414684867198415643820386974657549924394,-7748432550520555099242256815690549987399522779608414684867197071191844282729271999860555⟩
def b307 : Box := ⟨7748432550520555099242256815690549987399522779608414684867197071191844282729271999860555,7748432550520555099242256815690549987399522779608414684867198415643820386974657549924394⟩
def b308 : Box := ⟨-34684416314188537621788869826323450525490712199450986313697392058678229208700803958556724,-34684416314188537621788869826323450525490712199450986313697389530879173567123790199255767⟩
def b309 : Box := ⟨14184466707056841325323316449048829939462549338495541806642293806526964235403940273155492,14184466707056841325323316449048829939462549338495541806642296267713038960250242775280162⟩
def b310 : Box := ⟨-14184466707056841325323316449048829939462549338495541806642296267713038960250242775280162,-14184466707056841325323316449048829939462549338495541806642293806526964235403940273155492⟩
def b311 : Box := ⟨17640659777941935395609015841832986440871922557128019598493202998248006082398335970676317,17640659777941935395609015841832986440871922557128019598493206690735556881972056258687548⟩
def b312 : Box := ⟨-9155463869941480211172496184247547498081953997186488337477805943394398179782704686037570,-9155463869941480211172496184247547498081953997186488337477804354804523797302241482291113⟩
def b313 : Box := ⟨9155463869941480211172496184247547498081953997186488337477804354804523797302241482291113,9155463869941480211172496184247547498081953997186488337477805943394398179782704686037570⟩
def b314 : Box := ⟨-3265889559181902515353687136139463597726563492844903431350431660631302011460695379304440,-3265889559181902515353687136139463597726563492844903431350429215902815659458800211705542⟩
def b315 : Box := ⟨-1285079329995089922172093107273996035245312611327563405678748439407591310174175665546369,-1285079329995089922172093107273996035245312611327563405678747477443021372727219848265739⟩
def b316 : Box := ⟨1285079329995089922172093107273996035245312611327563405678747477443021372727219848265739,1285079329995089922172093107273996035245312611327563405678748439407591310174175665546369⟩
def b317 : Box := ⟨-10121929411450694576338364853730360712199238158131372925911289673327530555585221814590368,-10121929411450694576338364853730360712199238158131372925911288444581585593972573547217986⟩
def b318 : Box := ⟨12967011172776439412229104332035954695377693178046494272704876368347140130792342618090746,12967011172776439412229104332035954695377693178046494272704886074989395624898498569048950⟩
def b319 : Box := ⟨-12967011172776439412229104332035954695377693178046494272704886074989395624898498569048950,-12967011172776439412229104332035954695377693178046494272704876368347140130792342618090746⟩
def b320 : Box := ⟨17305930487588395248184721956140177278004455990866489875389507105383842810830084960039709,17305930487588395248184721956140177278004455990866489875389517704341817972290694130242742⟩
def b321 : Box := ⟨-23737722058111572441262828764454134274506773321109312463456952119434679363914934789023750,-23737722058111572441262828764454134274506773321109312463456934350222259606211398471771831⟩
def b322 : Box := ⟨23737722058111572441262828764454134274506773321109312463456934350222259606211398471771831,23737722058111572441262828764454134274506773321109312463456952119434679363914934789023750⟩
def b323 : Box := ⟨-10946694256076965180526041061869316250983938878341673850240457708455969602489405486784893,-10946694256076965180526041061869316250983938878341673850240437411444494203208855410232017⟩
def b324 : Box := ⟨15321679774512125466559504675831639212100956247235285027781234675220956507605075913652366,15321679774512125466559504675831639212100956247235285027781246144484177060651307264825609⟩
def b325 : Box := ⟨-15321679774512125466559504675831639212100956247235285027781246144484177060651307264825609,-15321679774512125466559504675831639212100956247235285027781234675220956507605075913652366⟩
def b326 : Box := ⟨2318980003429809929049511166001347228770966309892734570711956853763829021747028705850708,2318980003429809929049511166001347228770966309892734570711972015514600374366980345035182⟩
def b327 : Box := ⟨912484398225055921462027609410191116485087598291891961321819883869092024355859172799829,912484398225055921462027609410191116485087598291891961321825849794200552339603092371923⟩
def b328 : Box := ⟨-912484398225055921462027609410191116485087598291891961321825849794200552339603092371923,-912484398225055921462027609410191116485087598291891961321819883869092024355859172799829⟩
def b329 : Box := ⟨569239848410290439063610718753824137578358477441347387146550903885038574324466029595462,569239848410290439063610718753824137578358477441347387146556904093801591721334443504067⟩
def b330 : Box := ⟨-9207365732677137399826051743883716772804392261107437215587151142464066342415372645172746,-9207365732677137399826051743883716772804392261107437215587090943676542054457140682019471⟩
def b331 : Box := ⟨9207365732677137399826051743883716772804392261107437215587090943676542054457140682019471,9207365732677137399826051743883716772804392261107437215587151142464066342415372645172746⟩
def b332 : Box := ⟨-914563678773557176512313109846643939394845897023935710324198729650988501128081132570897,-914563678773557176512313109846643939394845897023935710324137302117519251557200902045240⟩
def b333 : Box := ⟨16855224826869119879784928886011166604544986033261863690181893199962654403722104219137261,16855224826869119879784928886011166604544986033261863690182003401308781638653045899289227⟩
def b334 : Box := ⟨-16855224826869119879784928886011166604544986033261863690182003401308781638653045899289227,-16855224826869119879784928886011166604544986033261863690181893199962654403722104219137261⟩
def b335 : Box := ⟨450705660719275368399793070129010673459469957604626185207503704075061172177039060750482,450705660719275368399793070129010673459469957604626185207624504379163568568589911105481⟩
def b336 : Box := ⟨-10879323495846848330470415917538988176996647680339053006628650124153516222944256691523587,-10879323495846848330470415917538988176996647680339053006628578993919033395367851415768326⟩
def b337 : Box := ⟨10879323495846848330470415917538988176996647680339053006628578993919033395367851415768326,10879323495846848330470415917538988176996647680339053006628650124153516222944256691523587⟩
def b338 : Box := ⟨-67370760230116850055625144330328073987291198002620843611878714536936207121554071016567,-67370760230116850055625144330328073987291198002620843611787287290977980264598718708430⟩
def b339 : Box := ⟨-26509399613459582190646188813853630668703314984713761107264497925436653008370329659943,-26509399613459582190646188813853630668703314984713761107228522653814569819655119267872⟩
def b340 : Box := ⟨26509399613459582190646188813853630668703314984713761107228522653814569819655119267872,26509399613459582190646188813853630668703314984713761107264497925436653008370329659943⟩
def b341 : Box := ⟨267491409244469934886174854656181739045811782219470767808719435328964903904810421220198,267491409244469934886174854656181739045811782219470767809082441517126845817869868906427⟩
def b342 : Box := ⟨-267491409244469934886174854656181739045811782219470767809082441517126845817869868906427,-267491409244469934886174854656181739045811782219470767808719435328964903904810421220198⟩
def b343 : Box := ⟨301748439165820504177435864097642398532546695221876619337468462367911728506596160689035,301748439165820504177435864097642398532546695221876619337837468764836687816524022283869⟩
def b344 : Box := ⟨-489676197619736257473254972690323487758712989864559923749270448631403901935693117952112,-489676197619736257473254972690323487758712989864559923748605920785692351806570045668937⟩
def b345 : Box := ⟨489676197619736257473254972690323487758712989864559923748605920785692351806570045668937,489676197619736257473254972690323487758712989864559923749270448631403901935693117952112⟩
def b346 : Box := ⟨-424887481153820919039058137156320451636132907159375786575592808865296149321511086901960,-424887481153820919039058137156320451636132907159375786574866853486115349621507784093128⟩
def b347 : Box := ⟨316064948218842754833351451178323453368895720632423760658902295401519997986013462425040,316064948218842754833351451178323453368895720632423760659331219576649916247747649722195⟩
def b348 : Box := ⟨-316064948218842754833351451178323453368895720632423760659331219576649916247747649722195,-316064948218842754833351451178323453368895720632423760658902295401519997986013462425040⟩
def b349 : Box := ⟨134640712500432613566441618950687220090574236972202424548172484498411255929291411028287,134640712500432613566441618950687220090574236972202424548722208977643570582576448680441⟩
def b350 : Box := ⟨-19674261892631164256282756092316887970316827256126966962884827253060955767639515275288,-19674261892631164256282756092316887970316827256126966962884827253060955765407483290544⟩
def b351 : Box := ⟨33333333333333333333333333333333333333333333333333333333333333333333333333333333333333,33333333333333333333333333333333333333333333333333333333333333333333333333333333333334⟩
def b352 : Box := ⟨119231750197411710576963624726410525332332377851477602230415692217962962176135829191809,119231750197411710576963624726410525332332377851477602230415692217962962177250069766758⟩
def b353 : Box := ⟨-92285654466146196189144378293696080790156705042573089898102513724032351423705215380454,-92285654466146196189144378293696080790156705042573089898102513724032351423504758026969⟩
def b354 : Box := ⟨20000000000000000000000000000000000000000000000000000000000000000000000000000000000000,20000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def b355 : Box := ⟨-13116174595087442837521837394877925313544551504084644641923218168707303845093010183526,-13116174595087442837521837394877925313544551504084644641923218168707303843604988860362⟩
def b356 : Box := ⟨89423812648058782932722718544807893999249283388608201672811769163472221632101871893858,89423812648058782932722718544807893999249283388608201672811769163472221632937552325067⟩
def b357 : Box := ⟨-73828523572916956951315502634956864632125364034058471918482010979225881138964172304363,-73828523572916956951315502634956864632125364034058471918482010979225881138803806421575⟩
def b358 : Box := ⟨13116174595087442837521837394877925313544551504084644641923218168707303843604988860362,13116174595087442837521837394877925313544551504084644641923218168707303845093010183526⟩
def b359 : Box := ⟨-89423812648058782932722718544807893999249283388608201672811769163472221632937552325067,-89423812648058782932722718544807893999249283388608201672811769163472221632101871893858⟩
def b360 : Box := ⟨73828523572916956951315502634956864632125364034058471918482010979225881138803806421575,73828523572916956951315502634956864632125364034058471918482010979225881138964172304363⟩
def b361 : Box := ⟨-16666666666666666666666666666666666666666666666666666666666666666666666666666666666667,-16666666666666666666666666666666666666666666666666666666666666666666666666666666666666⟩
def b362 : Box := ⟨132347924792499153414485462121288450645876929355562246872338910386670266019740818052171,132347924792499153414485462121288450645876929355562246872338910386670266022343079950284⟩
def b363 : Box := ⟨-181709467114204979121867096838503974789405988431181291570914282887504573056642767705521,-181709467114204979121867096838503974789405988431181291570914282887504573055606629920827⟩
def b364 : Box := ⟨93828523572916956951315502634956864632125364034058471918482010979225881138803806421575,93828523572916956951315502634956864632125364034058471918482010979225881138964172304363⟩
def b365 : Box := ⟨-291518308809654155032541846955851431981020372371082249889490627810164535708529920039540,-291518308809654155032541846955851431981020372371082249889490621065108565063517661208512⟩
def b366 : Box := ⟨406037765706040838322273384103350856844771919667759350744916041240339191752788876676808,406037765706040838322273384103350856844771919667759350744916051195768721458753178016424⟩
def b367 : Box := ⟨-235001475312244993583448109275712368636016004417567130913950573921757313510887910592161,-235001475312244993583448109275712368636016004417567130913950563980264316783941982974790⟩
def b368 : Box := ⟨51259769381235802098974781071726514557064601715131029976951669774322916245462887595516,51259769381235802098974781071726514557064601715131029976951672906447092210880877817946⟩
def b369 : Box := ⟨1961031291569172868887520311885086801652659334773884538503213794599353665571380203366235,1961031291569172868887520311885086801652659334773884538503213839973058925378680188807649⟩
def b370 : Box := ⟨2367069057275213707209793695988437658497431254441643889248129835839692857324169080043043,2367069057275213707209793695988437658497431254441643889248129891168827646837433366824073⟩
def b371 : Box := ⟨-2731398818001132435263193447822136031025223189070431267595505475085623202648356977733351,-2731398818001132435263193447822136031025223189070431267595505408115871256680852659856069⟩
def b372 : Box := ⟨-2966400293313377428846641557097848399661239193487998398509456049007380516159244888325512,-2966400293313377428846641557097848399661239193487998398509455972096135573464794642830859⟩
def b373 : Box := ⟨1580844951159277477019321656516354464995704660489551746189454857763651251111742569449196,1580844951159277477019321656516354464995704660489551746189454924639652731292108622108641⟩
def b374 : Box := ⟨1632104720540513279118296437588080979552769262204682776166406527537974167357205457044712,1632104720540513279118296437588080979552769262204682776166406597546099823502989499926587⟩
def b375 : Box := ⟨-344822293205804363137545210542882258955252216444717828604791584082151410336857859896716,-344822293205804363137545210542882258955252216444717828604791563012485003381983861555069⟩
def b376 : Box := ⟨-2692433232663056171828575644596803568823094635151751415741346186641647894527325761608080,-2692433232663056171828575644596803568823094635151751415741346124345002014524172658271088⟩
def b377 : Box := ⟨-5658833525976433600675217201694651968484333828639749814250802235649028410686570649933592,-5658833525976433600675217201694651968484333828639749814250802096441137587988967301101947⟩
def b378 : Box := ⟨3750123203469256240407631184757309975397031096242753493509085353469960493012376753275208,3750123203469256240407631184757309975397031096242753493509085445417287645625208876972872⟩
def b379 : Box := ⟨5382227924009769519525927622345390954949800358447436269675491881007934660369582210319920,5382227924009769519525927622345390954949800358447436269675492042963387469128198376899459⟩
def b380 : Box := ⟨-2170449548912110454068328196757529431674444462560248352536907421268881226287660844167713,-2170449548912110454068328196757529431674444462560248352536907329450270464231609776145389⟩
def b381 : Box := ⟨-2515271842117914817205873407300411690629696679004966181141699005351032636624518704064429,-2515271842117914817205873407300411690629696679004966181141698892462755467613593637700458⟩
def b382 : Box := ⟨473429978186374861570028196582650750188104302514155802468291049205308834848029094101245,473429978186374861570028196582650750188104302514155802468291078133286822289398321585206⟩
def b383 : Box := ⟨1390279984039872150248492732961534397671977471352151179140620221878280663634730893473987,1390279984039872150248492732961534397671977471352151179140620254046127497893503187278491⟩
def b384 : Box := ⟨6772507908049641669774420355306925352621777829799587448816112102886215324004313103793907,6772507908049641669774420355306925352621777829799587448816112297009514967021701564177950⟩
def b385 : Box := ⟨-1936434732797424773911851441522767790515379677366390562369412022740958366041551189718942,-1936434732797424773911851441522767790515379677366390562369411975262518798652575907617264⟩
def b386 : Box := ⟨-4451706574915339591117724848823179481145076356371356743511111028091991002666069893783371,-4451706574915339591117724848823179481145076356371356743511110867725274266266169545317722⟩
def b387 : Box := ⟨1120745550015466224204655973941067603580948730241571822261588266978926680467783048831640,1120745550015466224204655973941067603580948730241571822261588314390901527681252702086555⟩
def b388 : Box := ⟨1594175528201841085774684170523718353769053032755727624729879316184235515315812142932885,1594175528201841085774684170523718353769053032755727624729879392524188349970651023671761⟩
def b389 : Box := ⟨-244462969232455819818394577176796850667391002402812338869585854346318576538613228509563,-244462969232455819818394577176796850667391002402812338869585839408904980991822262935296⟩
def b390 : Box := ⟨-246954041105891060087606388027335875677241012622206558078062797993815602679532269383988,-246954041105891060087606388027335875677241012622206558078062792279873187777344853661220⟩
def b391 : Box := ⟨-4698660616021230651205331236850515356822317368993563301589173826085806605345602163167359,-4698660616021230651205331236850515356822317368993563301589173660005147454043514398978942⟩
def b392 : Box := ⟨343966962116902422845627673974050905062483288289452323184567100716614567958392125200027,343966962116902422845627673974050905062483288289452323184567109150162235455747502978388⟩
def b393 : Box := ⟨1938142490318743508620311844497769258831536321045179947914446416900850083274204268132912,1938142490318743508620311844497769258831536321045179947914446501674350585426398526650149⟩
def b394 : Box := ⟨-199076909547038624773505972278809824820341295600064446316795918825737716685028363150578,-199076909547038624773505972278809824820341295600064446316795910403996110863303313662450⟩
def b395 : Box := ⟨-443539878779494444591900549455606675487732298002876785186381773172056293223641591660141,-443539878779494444591900549455606675487732298002876785186381749812901091855125576597746⟩
def b396 : Box := ⟨43423712378620189671091028173095833389360874643554985055872724952016457203670124624281,43423712378620189671091028173095833389360874643554985055872727605334273354047446710207⟩
def b397 : Box := ⟨17086589793745267366324927023908838185688200571710343325650556591440972081820962531838,17086589793745267366324927023908838185688200571710343325650557635482364070293625939316⟩
def b398 : Box := ⟨-17086589793745267366324927023908838185688200571710343325650557635482364070293625939316,-17086589793745267366324927023908838185688200571710343325650556591440972081820962531838⟩
def b399 : Box := ⟨6755421318255896402408095428283016514436089629227877105490461545250732959934019477854591,6755421318255896402408095428283016514436089629227877105490461740418073994939880601646112⟩
def b400 : Box := ⟨-172411146602902181568772605271441129477626108222358914302395792041075705168428929948360,-172411146602902181568772605271441129477626108222358914302395781506242501690991930777531⟩
def b401 : Box := ⟨172411146602902181568772605271441129477626108222358914302395781506242501690991930777531,172411146602902181568772605271441129477626108222358914302395792041075705168428929948360⟩
def b402 : Box := ⟨-4526249469418328469636558631579074227344691260771204387286778044579564103654610232389828,-4526249469418328469636558631579074227344691260771204387286777867964071748875085469030582⟩
def b403 : Box := ⟨315619985457583241046685464388433833458736201676103868312194032803539223232019396067484,315619985457583241046685464388433833458736201676103868312194052088857881526265547723480⟩
def b404 : Box := ⟨-315619985457583241046685464388433833458736201676103868312194052088857881526265547723480,-315619985457583241046685464388433833458736201676103868312194032803539223232019396067484⟩
def b405 : Box := ⟨1622522504861160267573626380109335425372800119369076079602252364811992201747938720409432,1622522504861160267573626380109335425372800119369076079602252468870811362194379130582665⟩
def b406 : Box := ⟨-203719141027046516515328814313997375556159168669010282391321545288598813782177690424643,-203719141027046516515328814313997375556159168669010282391321532840754150826518552446072⟩
def b407 : Box := ⟨203719141027046516515328814313997375556159168669010282391321532840754150826518552446072,203719141027046516515328814313997375556159168669010282391321545288598813782177690424643⟩
def b408 : Box := ⟨-239820737752447928076571735141609299931573129333866502795060240331302142397123039214069,-239820737752447928076571735141609299931573129333866502795060204524302278072947886173103⟩
def b409 : Box := ⟨-94365920036513565573119156601350146596810322956962272300685780898425186586105350630948,-94365920036513565573119156601350146596810322956962272300685766808899328172951839747783⟩
def b410 : Box := ⟨94365920036513565573119156601350146596810322956962272300685766808899328172951839747783,94365920036513565573119156601350146596810322956962272300685780898425186586105350630948⟩
def b411 : Box := ⟨-5564467605939920035102098045093301821887523505682787541950116468840129082513618810185809,-5564467605939920035102098045093301821887523505682787541950116315542712401402861950470999⟩
def b412 : Box := ⟨952193308912279225172636945218486887690267977639473831435122603074919121662220052282553,952193308912279225172636945218486887690267977639473831435122745244382874339042042535185⟩
def b413 : Box := ⟨-952193308912279225172636945218486887690267977639473831435122745244382874339042042535185,-952193308912279225172636945218486887690267977639473831435122603074919121662220052282553⟩
def b414 : Box := ⟨5803228009343617177235458483064529626745821651588403274055338800006350085594977435319406,5803228009343617177235458483064529626745821651588403274055339137343154873277660549363559⟩
def b415 : Box := ⟨-1743107938397312532162290603039376741796573895083835193503226078467907797254540799093457,-1743107938397312532162290603039376741796573895083835193503225818209073225054367138153623⟩
def b416 : Box := ⟨1743107938397312532162290603039376741796573895083835193503225818209073225054367138153623,1743107938397312532162290603039376741796573895083835193503226078467907797254540799093457⟩
def b417 : Box := ⟨-2783141531021015937474268028539697485548117365687369193783552226370490878600243094236205,-2783141531021015937474268028539697485548117365687369193783551789496163951620544669937125⟩
def b418 : Box := ⟨1125101287273994800639344549563849300634689369735190137163849186467355709638046811791956,1125101287273994800639344549563849300634689369735190137163849354453252251898727146403289⟩
def b419 : Box := ⟨-1125101287273994800639344549563849300634689369735190137163849354453252251898727146403289,-1125101287273994800639344549563849300634689369735190137163849186467355709638046811791956⟩
def b420 : Box := ⟨497421217587165466934281830545486124738110749633885942438403010358739949849211574006143,497421217587165466934281830545486124738110749633885942438403282403455652556332318790709⟩
def b421 : Box := ⟨195727906115227284545223867477919664116834902785723984597350601417007099844734567251962,195727906115227284545223867477919664116834902785723984597350708462586764695931919969062⟩
def b422 : Box := ⟨-195727906115227284545223867477919664116834902785723984597350708462586764695931919969062,-195727906115227284545223867477919664116834902785723984597350601417007099844734567251962⟩
def b423 : Box := ⟨2171341151159986422664569828510517994380596351655919904650779127377106092628237160073981,2171341151159986422664569828510517994380596351655919904650779289751820546992698799572111⟩
def b424 : Box := ⟨-1974979976862585972644221324812989585481472181570217939656343063008753986372777373204158,-1974979976862585972644221324812989585481472181570217939656341982872146765773079888668740⟩
def b425 : Box := ⟨1974979976862585972644221324812989585481472181570217939656341982872146765773079888668740,1974979976862585972644221324812989585481472181570217939656343063008753986372777373204158⟩
def b426 : Box := ⟨-3589487629077334062457876720280312236406051324112569602293774485967982316740538921517069,-3589487629077334062457876720280312236406051324112569602293773252533958415030084577266841⟩
def b427 : Box := ⟨3615445775162513712270016718807244169511023728543705387125919293377636435827617302765180,3615445775162513712270016718807244169511023728543705387125921270701649298820330966758496⟩
def b428 : Box := ⟨-3615445775162513712270016718807244169511023728543705387125921270701649298820330966758496,-3615445775162513712270016718807244169511023728543705387125919293377636435827617302765180⟩
def b429 : Box := ⟨2187782234181103464965441764257285457234797923044697886929417529304700786774646468560910,2187782234181103464965441764257285457234797923044697886929419843965518437450043246598379⟩
def b430 : Box := ⟨-2333614922002320491105301092017660372884497199393097374505332198558937729699817832314109,-2333614922002320491105301092017660372884497199393097374505330922281236719748483555354545⟩
def b431 : Box := ⟨2333614922002320491105301092017660372884497199393097374505330922281236719748483555354545,2333614922002320491105301092017660372884497199393097374505332198558937729699817832314109⟩
def b432 : Box := ⟨-449526609018695446368966936522037112663620166294271819278221304089254158851759538881660,-449526609018695446368966936522037112663620166294271819278219590937226221920726837623016⟩
def b433 : Box := ⟨-176882084670804569278229803189602851119098573789851183221277015257403592029536751293335,-176882084670804569278229803189602851119098573789851183221276341157370401542231161533134⟩
def b434 : Box := ⟨176882084670804569278229803189602851119098573789851183221276341157370401542231161533134,176882084670804569278229803189602851119098573789851183221277015257403592029536751293335⟩
def b435 : Box := ⟨-114636224138849585754312043766248580861921798581231066668214286652794134166298758506406,-114636224138849585754312043766248580861921798581231066668213605807704973033980909915177⟩
def b436 : Box := ⟨1784817415279004297993599762818730483446400731296729020479040839851111246442527575533131,1784817415279004297993599762818730483446400731296729020479047641814583791908328739972697⟩
def b437 : Box := ⟨-1784817415279004297993599762818730483446400731296729020479047641814583791908328739972697,-1784817415279004297993599762818730483446400731296729020479040839851111246442527575533131⟩
def b438 : Box := ⟨386523735880982124670970065691787510934195620359190884171731485562522300719908420101284,386523735880982124670970065691787510934195620359190884171738449900709300550171224038980⟩
def b439 : Box := ⟨-3267329623137708783709435769150854597068322658612519009872947010591205952545568509555348,-3267329623137708783709435769150854597068322658612519009872934558753522670953371608291615⟩
def b440 : Box := ⟨3267329623137708783709435769150854597068322658612519009872934558753522670953371608291615,3267329623137708783709435769150854597068322658612519009872947010591205952545568509555348⟩
def b441 : Box := ⟨-322158005939625278748440951129457639337728665500050592420839927214459645787167313225454,-322158005939625278748440951129457639337728665500050592420826241942752462484516067711493⟩
def b442 : Box := ⟨2108920901548204501363032746043764077404640667399912991893389650997008047973802031914634,2108920901548204501363032746043764077404640667399912991893397688123279911518536059757646⟩
def b443 : Box := ⟨-2108920901548204501363032746043764077404640667399912991893397688123279911518536059757646,-2108920901548204501363032746043764077404640667399912991893389650997008047973802031914634⟩
def b444 : Box := ⟨78861332632898963602409018213521379830157255644784895036019841181420875256110408803264,78861332632898963602409018213521379830157255644784895036030192968510389476241214683745⟩
def b445 : Box := ⟨31030770228431091188997630083417679186434698822787375704677414328851901708472110353438,31030770228431091188997630083417679186434698822787375704681487604257018929830753970733⟩
def b446 : Box := ⟨-31030770228431091188997630083417679186434698822787375704681487604257018929830753970733,-31030770228431091188997630083417679186434698822787375704677414328851901708472110353438⟩
def b447 : Box := ⟨-313114011610055138497228783463174736686795638076408420757004797594428785707508989997900,-313114011610055138497228783463174736686795638076408420756963696468253055950125709164984⟩
def b448 : Box := ⟨313114011610055138497228783463174736686795638076408420756963696468253055950125709164984,313114011610055138497228783463174736686795638076408420757004797594428785707508989997900⟩
def b449 : Box := ⟨198477787471205552742916739696926155824873839495177354088749409815458921783826950658578,198477787471205552742916739696926155824873839495177354088791191786723812673528080082723⟩
def b450 : Box := ⟨573194029145605367516359404947764800881552406400751708797571703967375203073092468684035,573194029145605367516359404947764800881552406400751708797646944676003816510653772611425⟩
def b451 : Box := ⟨-573194029145605367516359404947764800881552406400751708797646944676003816510653772611425,-573194029145605367516359404947764800881552406400751708797571703967375203073092468684035⟩
def b452 : Box := ⟨-186670293264623242845389339255977289947356786041560824625915459113481515790745352510141,-186670293264623242845389339255977289947356786041560824625833254066665902522921244645055⟩
def b453 : Box := ⟨-369972120396880283810537269781529123211348722791915558781353827654342439209216751268003,-369972120396880283810537269781529123211348722791915558781305263009394924087549278675753⟩
def b454 : Box := ⟨369972120396880283810537269781529123211348722791915558781305263009394924087549278675753,369972120396880283810537269781529123211348722791915558781353827654342439209216751268003⟩
def b455 : Box := ⟨47814114457255005062096318652071483873620057291864966360465335794935278300381965450299,47814114457255005062096318652071483873620057291864966360527585711589976724700683556510⟩
def b456 : Box := ⟨18814148199925539380214012538475178055173676712917034861029831610518626752290057399770,18814148199925539380214012538475178055173676712917034861054326033779806739518014615234⟩
def b457 : Box := ⟨-18814148199925539380214012538475178055173676712917034861054326033779806739518014615234,-18814148199925539380214012538475178055173676712917034861029831610518626752290057399770⟩
def b458 : Box := ⟨-189842964726261956616475212153051120388747835456117571965337523999204428463312864699129,-189842964726261956616475212153051120388747835456117571965090364580571767432971392174427⟩
def b459 : Box := ⟨189842964726261956616475212153051120388747835456117571965090364580571767432971392174427,189842964726261956616475212153051120388747835456117571965337523999204428463312864699129⟩
def b460 : Box := ⟨158812194497830865427477582069633441202313136633330196260408876976314748503140638203694,158812194497830865427477582069633441202313136633330196260660109670352526754840754345691⟩
def b461 : Box := ⟨347531090342616447849487821300051206801545171190694100837535015431170018558056964765239,347531090342616447849487821300051206801545171190694100837987471398499175526461921415456⟩
def b462 : Box := ⟨-347531090342616447849487821300051206801545171190694100837987471398499175526461921415456,-347531090342616447849487821300051206801545171190694100837535015431170018558056964765239⟩
def b463 : Box := ⟨-149053302871410895106571081603125050976671331695516746749238061583040253742634970756878,-149053302871410895106571081603125050976671331695516746748743823644446205884528884682516⟩
def b464 : Box := ⟨-224316388273535035675322940337546748341591069739358530094231859144664530527367754888071,-224316388273535035675322940337546748341591069739358530093939818256052156177757595440881⟩
def b465 : Box := ⟨224316388273535035675322940337546748341591069739358530093939818256052156177757595440881,224316388273535035675322940337546748341591069739358530094231859144664530527367754888071⟩
def b466 : Box := ⟨37646095008911792829933601081569458394234283697797705468024359142570640387012242930740,37646095008911792829933601081569458394234283697797705468398605077998628004446510243016⟩
def b467 : Box := ⟨29883077320730613843213645658453822735915077991547392575100308972530160512130113414795,29883077320730613843213645658453822735915077991547392575400700448117701919444929942727⟩
def b468 : Box := ⟨-119170225550680281263357435944671228240756253703969354174137752610510093230504857342083,-119170225550680281263357435944671228240756253703969354173343123196328503965083954739789⟩
def b469 : Box := ⟨-94596081309810889042326659427995716693809694602431707285129626849690497804884162059809,-94596081309810889042326659427995716693809694602431707284488352019425706143866874173913⟩
def b470 : Box := ⟨64216113188019976385150922641637724508503442030898488975279250126624250698256476143885,64216113188019976385150922641637724508503442030898488976171757650926820610973880171778⟩
def b471 : Box := ⟨50974080450578456772280291883037543492659476206265483482709778803250138266095308989319,50974080450578456772280291883037543492659476206265483483423903387166241416880998491644⟩
def b472 : Box := ⟨32159932250652917392066279344562365437485799493348448621655452769470331526577294374085,32159932250652917392066279344562365437485799493348448622394071776647614664590941091874⟩
def b473 : Box := ⟨106876392391195645276557715778069550594844000908167771788985690035610236560308553292627,106876392391195645276557715778069550594844000908167771789433925794738886083575564395373⟩
def b474 : Box := ⟨-318011088762625273762500421378250901041288906251208014786607118829685912761202533609333,-318011088762625273762500421378250901041288906251208014785432927691376463537932219697755⟩
def b475 : Box := ⟨-252433883304327288514587915748889525919486741473248989541143777550824044394718476172376,-252433883304327288514587915748889525919486741473248989540183680361925170292062926313441⟩
def b476 : Box := ⟨49314555861493215662847948348752872613059953748627629796324684817087684111877684516659,49314555861493215662847948348752872613059953748627629797653788402911517524461095970428⟩
def b477 : Box := ⟨39145379766417615340057753623216812470260883099608040747180476226797075056700613425781,39145379766417615340057753623216812470260883099608040748239852455534860375487430192323⟩
def b478 : Box := ⟨65654779379877197530703942437070443138964198084321801854408998880611644876355732693653,65654779379877197530703942437070443138964198084321801855504350380971513383857759852266⟩
def b479 : Box := ⟨152311836159561309755533758947094325133445986852286139507705911779549084846893102563829,152311836159561309755533758947094325133445986852286139510247006271613982343996889760711⟩
def b480 : Box := ⟨48983383318640389583053569452258182054253033273871600587380988469258356651049296280398,48983383318640389583053569452258182054253033273871600589323206908386742444419742072853⟩
def b481 : Box := ⟨12985200828131080899100122578282045720374575720896681406861191424385604739243164472788,12985200828131080899100122578282045720374575720896681407393683776979012839930888733328⟩
def b482 : Box := ⟨147806594614608264772518263765842840718580162874831551127384552414332987522550236109645,147806594614608264772518263765842840718580162874831551133425918057469709730057337196214⟩
def b483 : Box := ⟨-208124263566492045145180056728519312071516204666317314551654083678727376963464400174822,-208124263566492045145180056728519312071516204666317314543046243168103301529301212333885⟩
def b484 : Box := ⟨65951576307035474608937644402717182729852398062387338244601396497488983959416647246458,65951576307035474608937644402717182729852398062387338247485686891104988050459985177734⟩
def b485 : Box := ⟨-12985200828131080899100122578282045720374575720896681407393683776979012839930888733328,-12985200828131080899100122578282045720374575720896681406861191424385604739243164472788⟩
def b486 : Box := ⟨-147806594614608264772518263765842840718580162874831551133425918057469709730057337196214,-147806594614608264772518263765842840718580162874831551127384552414332987522550236109645⟩
def b487 : Box := ⟨208124263566492045145180056728519312071516204666317314543046243168103301529301212333885,208124263566492045145180056728519312071516204666317314551654083678727376963464400174822⟩
def b488 : Box := ⟨-65951576307035474608937644402717182729852398062387338247485686891104988050459985177734,-65951576307035474608937644402717182729852398062387338244601396497488983959416647246458⟩
def b489 : Box := ⟨-31799349028056620279314135116757223775548252433813716268448009810758819579448903348562,-31799349028056620279314135116757223775548252433813716267891023034904231491533221872558⟩
def b490 : Box := ⟨11005599883222600654959318303790600483732973758498645126982958918845038773083301007480,11005599883222600654959318303790600483732973758498645133275557256019539232290518236046⟩
def b491 : Box := ⟨59070960695081150038608975125394261094844872970800567793808181585063047786666241577007,59070960695081150038608975125394261094844872970800567802910260034281171078935515492306⟩
def b492 : Box := ⟨-28305481298123681779004043321147724335618114364589632779461327748534347663447742246994,-28305481298123681779004043321147724335618114364589632776202791419490355954970137003442⟩
def b493 : Box := ⟨20024472372448676357156974360395496329324144454556074413739564419652700766851154895804,20024472372448676357156974360395496329324144454556074416089797587062328544806561230335⟩
def b494 : Box := ⟨79095433067529826395765949485789757424169017425356642207547746004715748553517396472811,79095433067529826395765949485789757424169017425356642219000057621343499623742076722641⟩
def b495 : Box := ⟨-55955392440283451111044962654334125051141694041940566756056351300153644298144031377345,-55955392440283451111044962654334125051141694041940566747828738908463532635801850894126⟩
def b496 : Box := ⟨-44949792557060850456085644350543524567408720283441921629073392381308605525060730369865,-44949792557060850456085644350543524567408720283441921614553181652443993403511332658080⟩
def b497 : Box := ⟨31799349028056620279314135116972417182850958236063133486971918001241266340913378790935,31799349028056620279314135116972417182850958236063133497315593658493026267769536820667⟩
def b498 : Box := ⟨215193407302705802249417218523908190482446761464475442373,215193407302705802249417229424570623588794776236314948109⟩
structure Domain (x : Inputs) : Prop where
  z : b0.covers x.z
  a : b1.covers x.a
  p : b2.covers x.p
  r : b3.covers x.r
private theorem c0 {x : Inputs} (h : Domain x) : b0.covers (v0 x) := h.z
private theorem c1 {x : Inputs} (h : Domain x) : b1.covers (v1 x) := h.a
private theorem c2 {x : Inputs} (h : Domain x) : b2.covers (v2 x) := h.p
private theorem c3 {x : Inputs} (h : Domain x) : b3.covers (v3 x) := h.r
private theorem c4 {x : Inputs} : b4.covers (v4 x) :=
  const_exact (b:=b4) (n:=42) (d:=1) (by decide +kernel)
private theorem c5 {x : Inputs} (h : Domain x) : b5.covers (v5 x) :=
  mul_sound (c:=b5) (c0 (x:=x) h) (c4 (x:=x)) (by decide +kernel)
private theorem c6 {x : Inputs} : b6.covers (v6 x) :=
  const_exact (b:=b6) (n:=(-84)) (d:=1) (by decide +kernel)
private theorem c7 {x : Inputs} (h : Domain x) : b7.covers (v7 x) :=
  add_exact (c:=b7) (c5 (x:=x) h) (c6 (x:=x)) (by decide +kernel)
private theorem c8 {x : Inputs} (h : Domain x) : b8.covers (v8 x) :=
  mul_sound (c:=b8) (c0 (x:=x) h) (c7 (x:=x) h) (by decide +kernel)
private theorem c9 {x : Inputs} : b9.covers (v9 x) :=
  const_exact (b:=b9) (n:=56) (d:=1) (by decide +kernel)
private theorem c10 {x : Inputs} (h : Domain x) : b10.covers (v10 x) :=
  add_exact (c:=b10) (c8 (x:=x) h) (c9 (x:=x)) (by decide +kernel)
private theorem c11 {x : Inputs} (h : Domain x) : b11.covers (v11 x) :=
  mul_sound (c:=b11) (c0 (x:=x) h) (c10 (x:=x) h) (by decide +kernel)
private theorem c12 {x : Inputs} : b12.covers (v12 x) :=
  const_exact (b:=b12) (n:=(-14)) (d:=1) (by decide +kernel)
private theorem c13 {x : Inputs} (h : Domain x) : b13.covers (v13 x) :=
  add_exact (c:=b13) (c11 (x:=x) h) (c12 (x:=x)) (by decide +kernel)
private theorem c14 {x : Inputs} (h : Domain x) : b14.covers (v14 x) :=
  mul_sound (c:=b14) (c0 (x:=x) h) (c13 (x:=x) h) (by decide +kernel)
private theorem c15 {x : Inputs} : b15.covers (v15 x) :=
  const_exact (b:=b15) (n:=1) (d:=1) (by decide +kernel)
private theorem c16 {x : Inputs} (h : Domain x) : b16.covers (v16 x) :=
  add_exact (c:=b16) (c14 (x:=x) h) (c15 (x:=x)) (by decide +kernel)
private theorem c17 {x : Inputs} : b17.covers (v17 x) :=
  const_exact (b:=b17) (n:=132) (d:=1) (by decide +kernel)
private theorem c18 {x : Inputs} (h : Domain x) : b18.covers (v18 x) :=
  mul_sound (c:=b18) (c0 (x:=x) h) (c17 (x:=x)) (by decide +kernel)
private theorem c19 {x : Inputs} : b19.covers (v19 x) :=
  const_exact (b:=b19) (n:=(-330)) (d:=1) (by decide +kernel)
private theorem c20 {x : Inputs} (h : Domain x) : b20.covers (v20 x) :=
  add_exact (c:=b20) (c18 (x:=x) h) (c19 (x:=x)) (by decide +kernel)
private theorem c21 {x : Inputs} (h : Domain x) : b21.covers (v21 x) :=
  mul_sound (c:=b21) (c0 (x:=x) h) (c20 (x:=x) h) (by decide +kernel)
private theorem c22 {x : Inputs} : b22.covers (v22 x) :=
  const_exact (b:=b22) (n:=300) (d:=1) (by decide +kernel)
private theorem c23 {x : Inputs} (h : Domain x) : b23.covers (v23 x) :=
  add_exact (c:=b23) (c21 (x:=x) h) (c22 (x:=x)) (by decide +kernel)
private theorem c24 {x : Inputs} (h : Domain x) : b24.covers (v24 x) :=
  mul_sound (c:=b24) (c0 (x:=x) h) (c23 (x:=x) h) (by decide +kernel)
private theorem c25 {x : Inputs} : b25.covers (v25 x) :=
  const_exact (b:=b25) (n:=(-120)) (d:=1) (by decide +kernel)
private theorem c26 {x : Inputs} (h : Domain x) : b26.covers (v26 x) :=
  add_exact (c:=b26) (c24 (x:=x) h) (c25 (x:=x)) (by decide +kernel)
private theorem c27 {x : Inputs} (h : Domain x) : b27.covers (v27 x) :=
  mul_sound (c:=b27) (c0 (x:=x) h) (c26 (x:=x) h) (by decide +kernel)
private theorem c28 {x : Inputs} : b28.covers (v28 x) :=
  const_exact (b:=b28) (n:=20) (d:=1) (by decide +kernel)
private theorem c29 {x : Inputs} (h : Domain x) : b29.covers (v29 x) :=
  add_exact (c:=b29) (c27 (x:=x) h) (c28 (x:=x)) (by decide +kernel)
private theorem c30 {x : Inputs} (h : Domain x) : b30.covers (v30 x) :=
  mul_sound (c:=b30) (c0 (x:=x) h) (c29 (x:=x) h) (by decide +kernel)
private theorem c31 {x : Inputs} : b31.covers (v31 x) :=
  const_exact (b:=b31) (n:=(-1)) (d:=1) (by decide +kernel)
private theorem c32 {x : Inputs} (h : Domain x) : b32.covers (v32 x) :=
  add_exact (c:=b32) (c30 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c33 {x : Inputs} (h : Domain x) : b33.covers (v33 x) :=
  mul_sound (c:=b33) (c0 (x:=x) h) (c0 (x:=x) h) (by decide +kernel)
private theorem c34 {x : Inputs} (h : Domain x) : b34.covers (v34 x) :=
  mul_sound (c:=b34) (c16 (x:=x) h) (c25 (x:=x)) (by decide +kernel)
private theorem c35 {x : Inputs} (h : Domain x) : b35.covers (v35 x) :=
  mul_sound (c:=b35) (c9 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c36 {x : Inputs} (h : Domain x) : b36.covers (v36 x) :=
  neg_exact (c:=b36) (c35 (x:=x) h) (by decide +kernel)
private theorem c37 {x : Inputs} (h : Domain x) : b37.covers (v37 x) :=
  add_exact (c:=b37) (c34 (x:=x) h) (c36 (x:=x) h) (by decide +kernel)
private theorem c38 {x : Inputs} (h : Domain x) : b38.covers (v38 x) :=
  mul_sound (c:=b38) (c33 (x:=x) h) (c37 (x:=x) h) (by decide +kernel)
private theorem c39 {x : Inputs} (h : Domain x) : b39.covers (v39 x) :=
  mul_sound (c:=b39) (c0 (x:=x) h) (c33 (x:=x) h) (by decide +kernel)
private theorem c40 {x : Inputs} (h : Domain x) : b40.covers (v40 x) :=
  mul_sound (c:=b40) (c16 (x:=x) h) (c22 (x:=x)) (by decide +kernel)
private theorem c41 {x : Inputs} (h : Domain x) : b41.covers (v41 x) :=
  mul_sound (c:=b41) (c6 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c42 {x : Inputs} (h : Domain x) : b42.covers (v42 x) :=
  neg_exact (c:=b42) (c41 (x:=x) h) (by decide +kernel)
private theorem c43 {x : Inputs} (h : Domain x) : b43.covers (v43 x) :=
  add_exact (c:=b43) (c40 (x:=x) h) (c42 (x:=x) h) (by decide +kernel)
private theorem c44 {x : Inputs} (h : Domain x) : b44.covers (v44 x) :=
  mul_sound (c:=b44) (c39 (x:=x) h) (c43 (x:=x) h) (by decide +kernel)
private theorem c45 {x : Inputs} (h : Domain x) : b45.covers (v45 x) :=
  mul_sound (c:=b45) (c33 (x:=x) h) (c33 (x:=x) h) (by decide +kernel)
private theorem c46 {x : Inputs} (h : Domain x) : b46.covers (v46 x) :=
  mul_sound (c:=b46) (c16 (x:=x) h) (c19 (x:=x)) (by decide +kernel)
private theorem c47 {x : Inputs} (h : Domain x) : b47.covers (v47 x) :=
  mul_sound (c:=b47) (c4 (x:=x)) (c32 (x:=x) h) (by decide +kernel)
private theorem c48 {x : Inputs} (h : Domain x) : b48.covers (v48 x) :=
  neg_exact (c:=b48) (c47 (x:=x) h) (by decide +kernel)
private theorem c49 {x : Inputs} (h : Domain x) : b49.covers (v49 x) :=
  add_exact (c:=b49) (c46 (x:=x) h) (c48 (x:=x) h) (by decide +kernel)
private theorem c50 {x : Inputs} (h : Domain x) : b50.covers (v50 x) :=
  mul_sound (c:=b50) (c45 (x:=x) h) (c49 (x:=x) h) (by decide +kernel)
private theorem c51 {x : Inputs} (h : Domain x) : b51.covers (v51 x) :=
  mul_sound (c:=b51) (c0 (x:=x) h) (c45 (x:=x) h) (by decide +kernel)
private theorem c52 {x : Inputs} (h : Domain x) : b52.covers (v52 x) :=
  mul_sound (c:=b52) (c16 (x:=x) h) (c17 (x:=x)) (by decide +kernel)
private theorem c53 {x : Inputs} (h : Domain x) : b53.covers (v53 x) :=
  mul_sound (c:=b53) (c51 (x:=x) h) (c52 (x:=x) h) (by decide +kernel)
private theorem c54 {x : Inputs} (h : Domain x) : b54.covers (v54 x) :=
  add_exact (c:=b54) (c50 (x:=x) h) (c53 (x:=x) h) (by decide +kernel)
private theorem c55 {x : Inputs} (h : Domain x) : b55.covers (v55 x) :=
  add_exact (c:=b55) (c44 (x:=x) h) (c54 (x:=x) h) (by decide +kernel)
private theorem c56 {x : Inputs} (h : Domain x) : b56.covers (v56 x) :=
  add_exact (c:=b56) (c38 (x:=x) h) (c55 (x:=x) h) (by decide +kernel)
private theorem c57 {x : Inputs} (h : Domain x) : b57.covers (v57 x) :=
  inv_exact (c:=b57) (c53 (x:=x) h) (by decide +kernel)
private theorem c58 {x : Inputs} (h : Domain x) : b58.covers (v58 x) :=
  mul_sound (c:=b58) (c56 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c59 {x : Inputs} (h : Domain x) : b59.covers (v59 x) :=
  mul_sound (c:=b59) (c55 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c60 {x : Inputs} (h : Domain x) : b60.covers (v60 x) :=
  mul_sound (c:=b60) (c54 (x:=x) h) (c57 (x:=x) h) (by decide +kernel)
private theorem c61 {x : Inputs} (h : Domain x) : b61.covers (v61 x) :=
  add_exact (c:=b61) (c1 (x:=x) h) (c60 (x:=x) h) (by decide +kernel)
private theorem c62 {x : Inputs} (h : Domain x) : b62.covers (v62 x) :=
  mul_sound (c:=b62) (c1 (x:=x) h) (c61 (x:=x) h) (by decide +kernel)
private theorem c63 {x : Inputs} (h : Domain x) : b63.covers (v63 x) :=
  add_exact (c:=b63) (c59 (x:=x) h) (c62 (x:=x) h) (by decide +kernel)
private theorem c64 {x : Inputs} (h : Domain x) : b64.covers (v64 x) :=
  mul_sound (c:=b64) (c1 (x:=x) h) (c63 (x:=x) h) (by decide +kernel)
private theorem c65 {x : Inputs} (h : Domain x) : b65.covers (v65 x) :=
  add_exact (c:=b65) (c58 (x:=x) h) (c64 (x:=x) h) (by decide +kernel)
private theorem c66 {x : Inputs} : b66.covers (v66 x) :=
  const_exact (b:=b66) (n:=6) (d:=1) (by decide +kernel)
private theorem c67 {x : Inputs} : b67.covers (v67 x) :=
  const_exact (b:=b67) (n:=2) (d:=1) (by decide +kernel)
private theorem c68 {x : Inputs} : b68.covers (v68 x) :=
  const_exact (b:=b68) (n:=1) (d:=2) (by decide +kernel)
private theorem c69 {x : Inputs} : b69.covers (v69 x) :=
  const_exact (b:=b69) (n:=3) (d:=1) (by decide +kernel)
private theorem c70 {x : Inputs} (h : Domain x) : b70.covers (v70 x) :=
  mul_sound (c:=b70) (c2 (x:=x) h) (c2 (x:=x) h) (by decide +kernel)
private theorem c71 {x : Inputs} (h : Domain x) : b71.covers (v71 x) :=
  neg_exact (c:=b71) (c2 (x:=x) h) (by decide +kernel)
private theorem c72 {x : Inputs} (h : Domain x) : b72.covers (v72 x) :=
  add_exact (c:=b72) (c61 (x:=x) h) (c71 (x:=x) h) (by decide +kernel)
private theorem c73 {x : Inputs} (h : Domain x) : b73.covers (v73 x) :=
  mul_sound (c:=b73) (c70 (x:=x) h) (c72 (x:=x) h) (by decide +kernel)
private theorem c74 {x : Inputs} (h : Domain x) : b74.covers (v74 x) :=
  add_exact (c:=b74) (c2 (x:=x) h) (c66 (x:=x)) (by decide +kernel)
private theorem c75 {x : Inputs} (h : Domain x) : b75.covers (v75 x) :=
  mul_sound (c:=b75) (c65 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c76 {x : Inputs} (h : Domain x) : b76.covers (v76 x) :=
  neg_exact (c:=b76) (c75 (x:=x) h) (by decide +kernel)
private theorem c77 {x : Inputs} (h : Domain x) : b77.covers (v77 x) :=
  add_exact (c:=b77) (c73 (x:=x) h) (c76 (x:=x) h) (by decide +kernel)
private theorem c78 {x : Inputs} : b78.covers (v78 x) :=
  const_exact (b:=b78) (n:=12) (d:=1) (by decide +kernel)
private theorem c79 {x : Inputs} (h : Domain x) : b79.covers (v79 x) :=
  mul_sound (c:=b79) (c77 (x:=x) h) (c78 (x:=x)) (by decide +kernel)
private theorem c80 {x : Inputs} (h : Domain x) : b80.covers (v80 x) :=
  mul_sound (c:=b80) (c2 (x:=x) h) (c70 (x:=x) h) (by decide +kernel)
private theorem c81 {x : Inputs} (h : Domain x) : b81.covers (v81 x) :=
  inv_exact (c:=b81) (c79 (x:=x) h) (by decide +kernel)
private theorem c82 {x : Inputs} (h : Domain x) : b82.covers (v82 x) :=
  mul_sound (c:=b82) (c80 (x:=x) h) (c81 (x:=x) h) (by decide +kernel)
private theorem c83 {x : Inputs} : b83.covers (v83 x) :=
  const_exact (b:=b83) (n:=1) (d:=4) (by decide +kernel)
private theorem c84 {x : Inputs} (h : Domain x) : b84.covers (v84 x) :=
  neg_exact (c:=b84) (c82 (x:=x) h) (by decide +kernel)
private theorem c85 {x : Inputs} (h : Domain x) : b85.covers (v85 x) :=
  add_exact (c:=b85) (c83 (x:=x)) (c84 (x:=x) h) (by decide +kernel)
private theorem c86 {x : Inputs} (h : Domain x) : b86.covers (v86 x) :=
  mul_sound (c:=b86) (c2 (x:=x) h) (c74 (x:=x) h) (by decide +kernel)
private theorem c87 {x : Inputs} (h : Domain x) : b87.covers (v87 x) :=
  mul_sound (c:=b87) (c65 (x:=x) h) (c86 (x:=x) h) (by decide +kernel)
private theorem c88 {x : Inputs} (h : Domain x) : b88.covers (v88 x) :=
  mul_sound (c:=b88) (c81 (x:=x) h) (c87 (x:=x) h) (by decide +kernel)
private theorem c89 {x : Inputs} (h : Domain x) : b89.covers (v89 x) :=
  neg_exact (c:=b89) (c88 (x:=x) h) (by decide +kernel)
private theorem c90 {x : Inputs} (h : Domain x) : b90.covers (v90 x) :=
  inv_exact (c:=b90) (c74 (x:=x) h) (by decide +kernel)
private theorem c91 {x : Inputs} (h : Domain x) : b91.covers (v91 x) :=
  mul_sound (c:=b91) (c70 (x:=x) h) (c90 (x:=x) h) (by decide +kernel)
private theorem c92 {x : Inputs} : b92.covers (v92 x) :=
  const_exact (b:=b92) (n:=(-2)) (d:=1) (by decide +kernel)
private theorem c93 {x : Inputs} (h : Domain x) : b93.covers (v93 x) :=
  mul_sound (c:=b93) (c2 (x:=x) h) (c92 (x:=x)) (by decide +kernel)
private theorem c94 {x : Inputs} : b94.covers (v94 x) :=
  const_exact (b:=b94) (n:=8) (d:=1) (by decide +kernel)
private theorem c95 {x : Inputs} (h : Domain x) : b95.covers (v95 x) :=
  mul_sound (c:=b95) (c2 (x:=x) h) (c94 (x:=x)) (by decide +kernel)
private theorem c96 {x : Inputs} (h : Domain x) : b96.covers (v96 x) :=
  add_exact (c:=b96) (c66 (x:=x)) (c95 (x:=x) h) (by decide +kernel)
private theorem c97 {x : Inputs} (h : Domain x) : b97.covers (v97 x) :=
  mul_sound (c:=b97) (c85 (x:=x) h) (c93 (x:=x) h) (by decide +kernel)
private theorem c98 {x : Inputs} (h : Domain x) : b98.covers (v98 x) :=
  mul_sound (c:=b98) (c89 (x:=x) h) (c96 (x:=x) h) (by decide +kernel)
private theorem c99 {x : Inputs} (h : Domain x) : b99.covers (v99 x) :=
  add_exact (c:=b99) (c97 (x:=x) h) (c98 (x:=x) h) (by decide +kernel)
private theorem c100 {x : Inputs} (h : Domain x) : b100.covers (v100 x) :=
  mul_sound (c:=b100) (c85 (x:=x) h) (c96 (x:=x) h) (by decide +kernel)
private theorem c101 {x : Inputs} (h : Domain x) : b101.covers (v101 x) :=
  mul_sound (c:=b101) (c31 (x:=x)) (c71 (x:=x) h) (by decide +kernel)
private theorem c102 {x : Inputs} (h : Domain x) : b102.covers (v102 x) :=
  mul_sound (c:=b102) (c2 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c103 {x : Inputs} (h : Domain x) : b103.covers (v103 x) :=
  add_exact (c:=b103) (c99 (x:=x) h) (c101 (x:=x) h) (by decide +kernel)
private theorem c104 {x : Inputs} (h : Domain x) : b104.covers (v104 x) :=
  add_exact (c:=b104) (c100 (x:=x) h) (c102 (x:=x) h) (by decide +kernel)
private theorem c105 {x : Inputs} (h : Domain x) : b105.covers (v105 x) :=
  mul_sound (c:=b105) (c2 (x:=x) h) (c67 (x:=x)) (by decide +kernel)
private theorem c106 {x : Inputs} (h : Domain x) : b106.covers (v106 x) :=
  add_exact (c:=b106) (c69 (x:=x)) (c105 (x:=x) h) (by decide +kernel)
private theorem c107 {x : Inputs} : b107.covers (v107 x) :=
  const_exact (b:=b107) (n:=10) (d:=1) (by decide +kernel)
private theorem c108 {x : Inputs} (h : Domain x) : b108.covers (v108 x) :=
  mul_sound (c:=b108) (c106 (x:=x) h) (c107 (x:=x)) (by decide +kernel)
private theorem c109 {x : Inputs} (h : Domain x) : b109.covers (v109 x) :=
  inv_exact (c:=b109) (c108 (x:=x) h) (by decide +kernel)
private theorem c110 {x : Inputs} (h : Domain x) : b110.covers (v110 x) :=
  mul_sound (c:=b110) (c103 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c111 {x : Inputs} (h : Domain x) : b111.covers (v111 x) :=
  mul_sound (c:=b111) (c104 (x:=x) h) (c109 (x:=x) h) (by decide +kernel)
private theorem c112 {x : Inputs} (h : Domain x) : b112.covers (v112 x) :=
  add_exact (c:=b112) (c3 (x:=x) h) (c31 (x:=x)) (by decide +kernel)
private theorem c113 {x : Inputs} (h : Domain x) : b113.covers (v113 x) :=
  mul_sound (c:=b113) (c3 (x:=x) h) (c85 (x:=x) h) (by decide +kernel)
private theorem c114 {x : Inputs} (h : Domain x) : b114.covers (v114 x) :=
  add_exact (c:=b114) (c89 (x:=x) h) (c113 (x:=x) h) (by decide +kernel)
private theorem c115 {x : Inputs} (h : Domain x) : b115.covers (v115 x) :=
  inv_exact (c:=b115) (c114 (x:=x) h) (by decide +kernel)
private theorem c116 {x : Inputs} (h : Domain x) : b116.covers (v116 x) :=
  mul_sound (c:=b116) (c112 (x:=x) h) (c115 (x:=x) h) (by decide +kernel)
private theorem c117 {x : Inputs} (h : Domain x) : b117.covers (v117 x) :=
  add_exact (c:=b117) (c15 (x:=x)) (c116 (x:=x) h) (by decide +kernel)
private theorem c118 {x : Inputs} (h : Domain x) : b118.covers (v118 x) :=
  mul_sound (c:=b118) (c31 (x:=x)) (c85 (x:=x) h) (by decide +kernel)
private theorem c119 {x : Inputs} (h : Domain x) : b119.covers (v119 x) :=
  add_exact (c:=b119) (c89 (x:=x) h) (c118 (x:=x) h) (by decide +kernel)
private theorem c120 {x : Inputs} (h : Domain x) : b120.covers (v120 x) :=
  mul_sound (c:=b120) (c110 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c121 {x : Inputs} (h : Domain x) : b121.covers (v121 x) :=
  mul_sound (c:=b121) (c111 (x:=x) h) (c117 (x:=x) h) (by decide +kernel)
private theorem c122 {x : Inputs} (h : Domain x) : b122.covers (v122 x) :=
  mul_sound (c:=b122) (c31 (x:=x)) (c120 (x:=x) h) (by decide +kernel)
private theorem c123 {x : Inputs} (h : Domain x) : b123.covers (v123 x) :=
  mul_sound (c:=b123) (c31 (x:=x)) (c121 (x:=x) h) (by decide +kernel)
private theorem c124 {x : Inputs} (h : Domain x) : b124.covers (v124 x) :=
  add_exact (c:=b124) (c119 (x:=x) h) (c122 (x:=x) h) (by decide +kernel)
private theorem c125 {x : Inputs} (h : Domain x) : b125.covers (v125 x) :=
  add_exact (c:=b125) (c85 (x:=x) h) (c123 (x:=x) h) (by decide +kernel)
private theorem c126 {x : Inputs} (h : Domain x) : b126.covers (v126 x) :=
  neg_exact (c:=b126) (c124 (x:=x) h) (by decide +kernel)
private theorem c127 {x : Inputs} (h : Domain x) : b127.covers (v127 x) :=
  inv_exact (c:=b127) (c125 (x:=x) h) (by decide +kernel)
private theorem c128 {x : Inputs} (h : Domain x) : b128.covers (v128 x) :=
  mul_sound (c:=b128) (c126 (x:=x) h) (c127 (x:=x) h) (by decide +kernel)
private theorem c129 {x : Inputs} (h : Domain x) : b129.covers (v129 x) :=
  neg_exact (c:=b129) (c3 (x:=x) h) (by decide +kernel)
private theorem c130 {x : Inputs} (h : Domain x) : b130.covers (v130 x) :=
  add_exact (c:=b130) (c128 (x:=x) h) (c129 (x:=x) h) (by decide +kernel)
private theorem c131 {x : Inputs} (h : Domain x) : b131.covers (v131 x) :=
  add_exact (c:=b131) (c85 (x:=x) h) (c89 (x:=x) h) (by decide +kernel)
private theorem c132 {x : Inputs} (h : Domain x) : b132.covers (v132 x) :=
  inv_exact (c:=b132) (c131 (x:=x) h) (by decide +kernel)
private theorem c133 {x : Inputs} (h : Domain x) : b133.covers (v133 x) :=
  mul_sound (c:=b133) (c82 (x:=x) h) (c132 (x:=x) h) (by decide +kernel)
private theorem c134 {x : Inputs} (h : Domain x) : b134.covers (v134 x) :=
  mul_sound (c:=b134) (c65 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c135 {x : Inputs} (h : Domain x) : b135.covers (v135 x) :=
  mul_sound (c:=b135) (c63 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c136 {x : Inputs} (h : Domain x) : b136.covers (v136 x) :=
  mul_sound (c:=b136) (c61 (x:=x) h) (c133 (x:=x) h) (by decide +kernel)
private theorem c137 {x : Inputs} (h : Domain x) : b137.covers (v137 x) :=
  add_exact (c:=b137) (c91 (x:=x) h) (c135 (x:=x) h) (by decide +kernel)
private theorem c138 {x : Inputs} (h : Domain x) : b138.covers (v138 x) :=
  add_exact (c:=b138) (c2 (x:=x) h) (c136 (x:=x) h) (by decide +kernel)
private theorem c139 {x : Inputs} (h : Domain x) : b139.covers (v139 x) :=
  add_exact (c:=b139) (c15 (x:=x)) (c133 (x:=x) h) (by decide +kernel)
private theorem c140 {x : Inputs} (h : Domain x) : b140.covers (v140 x) :=
  mul_sound (c:=b140) (c0 (x:=x) h) (c12 (x:=x)) (by decide +kernel)
private theorem c141 {x : Inputs} (h : Domain x) : b141.covers (v141 x) :=
  mul_sound (c:=b141) (c9 (x:=x)) (c33 (x:=x) h) (by decide +kernel)
private theorem c142 {x : Inputs} (h : Domain x) : b142.covers (v142 x) :=
  mul_sound (c:=b142) (c6 (x:=x)) (c39 (x:=x) h) (by decide +kernel)
private theorem c143 {x : Inputs} (h : Domain x) : b143.covers (v143 x) :=
  mul_sound (c:=b143) (c4 (x:=x)) (c45 (x:=x) h) (by decide +kernel)
private theorem c144 {x : Inputs} (h : Domain x) : b144.covers (v144 x) :=
  mul_sound (c:=b144) (c31 (x:=x)) (c65 (x:=x) h) (by decide +kernel)
private theorem c145 {x : Inputs} (h : Domain x) : b145.covers (v145 x) :=
  mul_sound (c:=b145) (c31 (x:=x)) (c63 (x:=x) h) (by decide +kernel)
private theorem c146 {x : Inputs} (h : Domain x) : b146.covers (v146 x) :=
  mul_sound (c:=b146) (c31 (x:=x)) (c61 (x:=x) h) (by decide +kernel)
private theorem c147 {x : Inputs} (h : Domain x) : b147.covers (v147 x) :=
  add_exact (c:=b147) (c65 (x:=x) h) (c145 (x:=x) h) (by decide +kernel)
private theorem c148 {x : Inputs} (h : Domain x) : b148.covers (v148 x) :=
  add_exact (c:=b148) (c63 (x:=x) h) (c146 (x:=x) h) (by decide +kernel)
private theorem c149 {x : Inputs} (h : Domain x) : b149.covers (v149 x) :=
  add_exact (c:=b149) (c31 (x:=x)) (c61 (x:=x) h) (by decide +kernel)
private theorem c150 {x : Inputs} (h : Domain x) : b150.covers (v150 x) :=
  mul_sound (c:=b150) (c139 (x:=x) h) (c144 (x:=x) h) (by decide +kernel)
private theorem c151 {x : Inputs} (h : Domain x) : b151.covers (v151 x) :=
  neg_exact (c:=b151) (c150 (x:=x) h) (by decide +kernel)
private theorem c152 {x : Inputs} (h : Domain x) : b152.covers (v152 x) :=
  mul_sound (c:=b152) (c139 (x:=x) h) (c147 (x:=x) h) (by decide +kernel)
private theorem c153 {x : Inputs} (h : Domain x) : b153.covers (v153 x) :=
  neg_exact (c:=b153) (c152 (x:=x) h) (by decide +kernel)
private theorem c154 {x : Inputs} (h : Domain x) : b154.covers (v154 x) :=
  add_exact (c:=b154) (c134 (x:=x) h) (c153 (x:=x) h) (by decide +kernel)
private theorem c155 {x : Inputs} (h : Domain x) : b155.covers (v155 x) :=
  mul_sound (c:=b155) (c139 (x:=x) h) (c148 (x:=x) h) (by decide +kernel)
private theorem c156 {x : Inputs} (h : Domain x) : b156.covers (v156 x) :=
  neg_exact (c:=b156) (c155 (x:=x) h) (by decide +kernel)
private theorem c157 {x : Inputs} (h : Domain x) : b157.covers (v157 x) :=
  add_exact (c:=b157) (c137 (x:=x) h) (c156 (x:=x) h) (by decide +kernel)
private theorem c158 {x : Inputs} (h : Domain x) : b158.covers (v158 x) :=
  mul_sound (c:=b158) (c139 (x:=x) h) (c149 (x:=x) h) (by decide +kernel)
private theorem c159 {x : Inputs} (h : Domain x) : b159.covers (v159 x) :=
  neg_exact (c:=b159) (c158 (x:=x) h) (by decide +kernel)
private theorem c160 {x : Inputs} (h : Domain x) : b160.covers (v160 x) :=
  add_exact (c:=b160) (c138 (x:=x) h) (c159 (x:=x) h) (by decide +kernel)
private theorem c161 {x : Inputs} (h : Domain x) : b161.covers (v161 x) :=
  mul_sound (c:=b161) (c144 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c162 {x : Inputs} (h : Domain x) : b162.covers (v162 x) :=
  neg_exact (c:=b162) (c161 (x:=x) h) (by decide +kernel)
private theorem c163 {x : Inputs} (h : Domain x) : b163.covers (v163 x) :=
  mul_sound (c:=b163) (c147 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c164 {x : Inputs} (h : Domain x) : b164.covers (v164 x) :=
  neg_exact (c:=b164) (c163 (x:=x) h) (by decide +kernel)
private theorem c165 {x : Inputs} (h : Domain x) : b165.covers (v165 x) :=
  add_exact (c:=b165) (c151 (x:=x) h) (c164 (x:=x) h) (by decide +kernel)
private theorem c166 {x : Inputs} (h : Domain x) : b166.covers (v166 x) :=
  mul_sound (c:=b166) (c148 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c167 {x : Inputs} (h : Domain x) : b167.covers (v167 x) :=
  neg_exact (c:=b167) (c166 (x:=x) h) (by decide +kernel)
private theorem c168 {x : Inputs} (h : Domain x) : b168.covers (v168 x) :=
  add_exact (c:=b168) (c154 (x:=x) h) (c167 (x:=x) h) (by decide +kernel)
private theorem c169 {x : Inputs} (h : Domain x) : b169.covers (v169 x) :=
  mul_sound (c:=b169) (c149 (x:=x) h) (c160 (x:=x) h) (by decide +kernel)
private theorem c170 {x : Inputs} (h : Domain x) : b170.covers (v170 x) :=
  neg_exact (c:=b170) (c169 (x:=x) h) (by decide +kernel)
private theorem c171 {x : Inputs} (h : Domain x) : b171.covers (v171 x) :=
  add_exact (c:=b171) (c157 (x:=x) h) (c170 (x:=x) h) (by decide +kernel)
private theorem c172 {x : Inputs} (h : Domain x) : b172.covers (v172 x) :=
  mul_sound (c:=b172) (c144 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c173 {x : Inputs} (h : Domain x) : b173.covers (v173 x) :=
  neg_exact (c:=b173) (c172 (x:=x) h) (by decide +kernel)
private theorem c174 {x : Inputs} (h : Domain x) : b174.covers (v174 x) :=
  mul_sound (c:=b174) (c147 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c175 {x : Inputs} (h : Domain x) : b175.covers (v175 x) :=
  neg_exact (c:=b175) (c174 (x:=x) h) (by decide +kernel)
private theorem c176 {x : Inputs} (h : Domain x) : b176.covers (v176 x) :=
  add_exact (c:=b176) (c162 (x:=x) h) (c175 (x:=x) h) (by decide +kernel)
private theorem c177 {x : Inputs} (h : Domain x) : b177.covers (v177 x) :=
  mul_sound (c:=b177) (c148 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c178 {x : Inputs} (h : Domain x) : b178.covers (v178 x) :=
  neg_exact (c:=b178) (c177 (x:=x) h) (by decide +kernel)
private theorem c179 {x : Inputs} (h : Domain x) : b179.covers (v179 x) :=
  add_exact (c:=b179) (c165 (x:=x) h) (c178 (x:=x) h) (by decide +kernel)
private theorem c180 {x : Inputs} (h : Domain x) : b180.covers (v180 x) :=
  mul_sound (c:=b180) (c149 (x:=x) h) (c171 (x:=x) h) (by decide +kernel)
private theorem c181 {x : Inputs} (h : Domain x) : b181.covers (v181 x) :=
  neg_exact (c:=b181) (c180 (x:=x) h) (by decide +kernel)
private theorem c182 {x : Inputs} (h : Domain x) : b182.covers (v182 x) :=
  add_exact (c:=b182) (c168 (x:=x) h) (c181 (x:=x) h) (by decide +kernel)
private theorem c183 {x : Inputs} (h : Domain x) : b183.covers (v183 x) :=
  inv_exact (c:=b183) (c138 (x:=x) h) (by decide +kernel)
private theorem c184 {x : Inputs} (h : Domain x) : b184.covers (v184 x) :=
  mul_sound (c:=b184) (c157 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c185 {x : Inputs} (h : Domain x) : b185.covers (v185 x) :=
  mul_sound (c:=b185) (c168 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c186 {x : Inputs} (h : Domain x) : b186.covers (v186 x) :=
  mul_sound (c:=b186) (c179 (x:=x) h) (c183 (x:=x) h) (by decide +kernel)
private theorem c187 {x : Inputs} (h : Domain x) : b187.covers (v187 x) :=
  mul_sound (c:=b187) (c137 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c188 {x : Inputs} (h : Domain x) : b188.covers (v188 x) :=
  neg_exact (c:=b188) (c187 (x:=x) h) (by decide +kernel)
private theorem c189 {x : Inputs} (h : Domain x) : b189.covers (v189 x) :=
  add_exact (c:=b189) (c154 (x:=x) h) (c188 (x:=x) h) (by decide +kernel)
private theorem c190 {x : Inputs} (h : Domain x) : b190.covers (v190 x) :=
  mul_sound (c:=b190) (c137 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c191 {x : Inputs} (h : Domain x) : b191.covers (v191 x) :=
  neg_exact (c:=b191) (c190 (x:=x) h) (by decide +kernel)
private theorem c192 {x : Inputs} (h : Domain x) : b192.covers (v192 x) :=
  add_exact (c:=b192) (c165 (x:=x) h) (c191 (x:=x) h) (by decide +kernel)
private theorem c193 {x : Inputs} (h : Domain x) : b193.covers (v193 x) :=
  mul_sound (c:=b193) (c137 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c194 {x : Inputs} (h : Domain x) : b194.covers (v194 x) :=
  neg_exact (c:=b194) (c193 (x:=x) h) (by decide +kernel)
private theorem c195 {x : Inputs} (h : Domain x) : b195.covers (v195 x) :=
  add_exact (c:=b195) (c176 (x:=x) h) (c194 (x:=x) h) (by decide +kernel)
private theorem c196 {x : Inputs} (h : Domain x) : b196.covers (v196 x) :=
  mul_sound (c:=b196) (c134 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c197 {x : Inputs} (h : Domain x) : b197.covers (v197 x) :=
  neg_exact (c:=b197) (c196 (x:=x) h) (by decide +kernel)
private theorem c198 {x : Inputs} (h : Domain x) : b198.covers (v198 x) :=
  add_exact (c:=b198) (c151 (x:=x) h) (c197 (x:=x) h) (by decide +kernel)
private theorem c199 {x : Inputs} (h : Domain x) : b199.covers (v199 x) :=
  mul_sound (c:=b199) (c134 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c200 {x : Inputs} (h : Domain x) : b200.covers (v200 x) :=
  neg_exact (c:=b200) (c199 (x:=x) h) (by decide +kernel)
private theorem c201 {x : Inputs} (h : Domain x) : b201.covers (v201 x) :=
  add_exact (c:=b201) (c162 (x:=x) h) (c200 (x:=x) h) (by decide +kernel)
private theorem c202 {x : Inputs} (h : Domain x) : b202.covers (v202 x) :=
  mul_sound (c:=b202) (c134 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c203 {x : Inputs} (h : Domain x) : b203.covers (v203 x) :=
  neg_exact (c:=b203) (c202 (x:=x) h) (by decide +kernel)
private theorem c204 {x : Inputs} (h : Domain x) : b204.covers (v204 x) :=
  add_exact (c:=b204) (c173 (x:=x) h) (c203 (x:=x) h) (by decide +kernel)
private theorem c205 {x : Inputs} (h : Domain x) : b205.covers (v205 x) :=
  mul_sound (c:=b205) (c139 (x:=x) h) (c184 (x:=x) h) (by decide +kernel)
private theorem c206 {x : Inputs} (h : Domain x) : b206.covers (v206 x) :=
  neg_exact (c:=b206) (c205 (x:=x) h) (by decide +kernel)
private theorem c207 {x : Inputs} (h : Domain x) : b207.covers (v207 x) :=
  add_exact (c:=b207) (c160 (x:=x) h) (c206 (x:=x) h) (by decide +kernel)
private theorem c208 {x : Inputs} (h : Domain x) : b208.covers (v208 x) :=
  mul_sound (c:=b208) (c139 (x:=x) h) (c185 (x:=x) h) (by decide +kernel)
private theorem c209 {x : Inputs} (h : Domain x) : b209.covers (v209 x) :=
  neg_exact (c:=b209) (c208 (x:=x) h) (by decide +kernel)
private theorem c210 {x : Inputs} (h : Domain x) : b210.covers (v210 x) :=
  add_exact (c:=b210) (c171 (x:=x) h) (c209 (x:=x) h) (by decide +kernel)
private theorem c211 {x : Inputs} (h : Domain x) : b211.covers (v211 x) :=
  mul_sound (c:=b211) (c139 (x:=x) h) (c186 (x:=x) h) (by decide +kernel)
private theorem c212 {x : Inputs} (h : Domain x) : b212.covers (v212 x) :=
  neg_exact (c:=b212) (c211 (x:=x) h) (by decide +kernel)
private theorem c213 {x : Inputs} (h : Domain x) : b213.covers (v213 x) :=
  add_exact (c:=b213) (c182 (x:=x) h) (c212 (x:=x) h) (by decide +kernel)
private theorem c214 {x : Inputs} (h : Domain x) : b214.covers (v214 x) :=
  inv_exact (c:=b214) (c189 (x:=x) h) (by decide +kernel)
private theorem c215 {x : Inputs} (h : Domain x) : b215.covers (v215 x) :=
  mul_sound (c:=b215) (c192 (x:=x) h) (c214 (x:=x) h) (by decide +kernel)
private theorem c216 {x : Inputs} (h : Domain x) : b216.covers (v216 x) :=
  mul_sound (c:=b216) (c195 (x:=x) h) (c214 (x:=x) h) (by decide +kernel)
private theorem c217 {x : Inputs} (h : Domain x) : b217.covers (v217 x) :=
  mul_sound (c:=b217) (c184 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c218 {x : Inputs} (h : Domain x) : b218.covers (v218 x) :=
  neg_exact (c:=b218) (c217 (x:=x) h) (by decide +kernel)
private theorem c219 {x : Inputs} (h : Domain x) : b219.covers (v219 x) :=
  add_exact (c:=b219) (c185 (x:=x) h) (c218 (x:=x) h) (by decide +kernel)
private theorem c220 {x : Inputs} (h : Domain x) : b220.covers (v220 x) :=
  mul_sound (c:=b220) (c184 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c221 {x : Inputs} (h : Domain x) : b221.covers (v221 x) :=
  neg_exact (c:=b221) (c220 (x:=x) h) (by decide +kernel)
private theorem c222 {x : Inputs} (h : Domain x) : b222.covers (v222 x) :=
  add_exact (c:=b222) (c186 (x:=x) h) (c221 (x:=x) h) (by decide +kernel)
private theorem c223 {x : Inputs} (h : Domain x) : b223.covers (v223 x) :=
  mul_sound (c:=b223) (c198 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c224 {x : Inputs} (h : Domain x) : b224.covers (v224 x) :=
  neg_exact (c:=b224) (c223 (x:=x) h) (by decide +kernel)
private theorem c225 {x : Inputs} (h : Domain x) : b225.covers (v225 x) :=
  add_exact (c:=b225) (c201 (x:=x) h) (c224 (x:=x) h) (by decide +kernel)
private theorem c226 {x : Inputs} (h : Domain x) : b226.covers (v226 x) :=
  mul_sound (c:=b226) (c198 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c227 {x : Inputs} (h : Domain x) : b227.covers (v227 x) :=
  neg_exact (c:=b227) (c226 (x:=x) h) (by decide +kernel)
private theorem c228 {x : Inputs} (h : Domain x) : b228.covers (v228 x) :=
  add_exact (c:=b228) (c204 (x:=x) h) (c227 (x:=x) h) (by decide +kernel)
private theorem c229 {x : Inputs} (h : Domain x) : b229.covers (v229 x) :=
  mul_sound (c:=b229) (c207 (x:=x) h) (c215 (x:=x) h) (by decide +kernel)
private theorem c230 {x : Inputs} (h : Domain x) : b230.covers (v230 x) :=
  neg_exact (c:=b230) (c229 (x:=x) h) (by decide +kernel)
private theorem c231 {x : Inputs} (h : Domain x) : b231.covers (v231 x) :=
  add_exact (c:=b231) (c210 (x:=x) h) (c230 (x:=x) h) (by decide +kernel)
private theorem c232 {x : Inputs} (h : Domain x) : b232.covers (v232 x) :=
  mul_sound (c:=b232) (c207 (x:=x) h) (c216 (x:=x) h) (by decide +kernel)
private theorem c233 {x : Inputs} (h : Domain x) : b233.covers (v233 x) :=
  neg_exact (c:=b233) (c232 (x:=x) h) (by decide +kernel)
private theorem c234 {x : Inputs} (h : Domain x) : b234.covers (v234 x) :=
  add_exact (c:=b234) (c213 (x:=x) h) (c233 (x:=x) h) (by decide +kernel)
private theorem c235 {x : Inputs} (h : Domain x) : b235.covers (v235 x) :=
  inv_exact (c:=b235) (c225 (x:=x) h) (by decide +kernel)
private theorem c236 {x : Inputs} (h : Domain x) : b236.covers (v236 x) :=
  mul_sound (c:=b236) (c228 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c237 {x : Inputs} (h : Domain x) : b237.covers (v237 x) :=
  mul_sound (c:=b237) (c219 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c238 {x : Inputs} (h : Domain x) : b238.covers (v238 x) :=
  neg_exact (c:=b238) (c237 (x:=x) h) (by decide +kernel)
private theorem c239 {x : Inputs} (h : Domain x) : b239.covers (v239 x) :=
  add_exact (c:=b239) (c222 (x:=x) h) (c238 (x:=x) h) (by decide +kernel)
private theorem c240 {x : Inputs} (h : Domain x) : b240.covers (v240 x) :=
  mul_sound (c:=b240) (c219 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c241 {x : Inputs} (h : Domain x) : b241.covers (v241 x) :=
  neg_exact (c:=b241) (c240 (x:=x) h) (by decide +kernel)
private theorem c242 {x : Inputs} (h : Domain x) : b242.covers (v242 x) :=
  mul_sound (c:=b242) (c215 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c243 {x : Inputs} (h : Domain x) : b243.covers (v243 x) :=
  neg_exact (c:=b243) (c242 (x:=x) h) (by decide +kernel)
private theorem c244 {x : Inputs} (h : Domain x) : b244.covers (v244 x) :=
  add_exact (c:=b244) (c216 (x:=x) h) (c243 (x:=x) h) (by decide +kernel)
private theorem c245 {x : Inputs} (h : Domain x) : b245.covers (v245 x) :=
  mul_sound (c:=b245) (c215 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c246 {x : Inputs} (h : Domain x) : b246.covers (v246 x) :=
  neg_exact (c:=b246) (c245 (x:=x) h) (by decide +kernel)
private theorem c247 {x : Inputs} (h : Domain x) : b247.covers (v247 x) :=
  mul_sound (c:=b247) (c231 (x:=x) h) (c236 (x:=x) h) (by decide +kernel)
private theorem c248 {x : Inputs} (h : Domain x) : b248.covers (v248 x) :=
  neg_exact (c:=b248) (c247 (x:=x) h) (by decide +kernel)
private theorem c249 {x : Inputs} (h : Domain x) : b249.covers (v249 x) :=
  add_exact (c:=b249) (c234 (x:=x) h) (c248 (x:=x) h) (by decide +kernel)
private theorem c250 {x : Inputs} (h : Domain x) : b250.covers (v250 x) :=
  mul_sound (c:=b250) (c231 (x:=x) h) (c235 (x:=x) h) (by decide +kernel)
private theorem c251 {x : Inputs} (h : Domain x) : b251.covers (v251 x) :=
  neg_exact (c:=b251) (c250 (x:=x) h) (by decide +kernel)
private theorem c252 {x : Inputs} (h : Domain x) : b252.covers (v252 x) :=
  inv_exact (c:=b252) (c249 (x:=x) h) (by decide +kernel)
private theorem c253 {x : Inputs} (h : Domain x) : b253.covers (v253 x) :=
  mul_sound (c:=b253) (c251 (x:=x) h) (c252 (x:=x) h) (by decide +kernel)
private theorem c254 {x : Inputs} (h : Domain x) : b254.covers (v254 x) :=
  mul_sound (c:=b254) (c239 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c255 {x : Inputs} (h : Domain x) : b255.covers (v255 x) :=
  neg_exact (c:=b255) (c254 (x:=x) h) (by decide +kernel)
private theorem c256 {x : Inputs} (h : Domain x) : b256.covers (v256 x) :=
  add_exact (c:=b256) (c241 (x:=x) h) (c255 (x:=x) h) (by decide +kernel)
private theorem c257 {x : Inputs} (h : Domain x) : b257.covers (v257 x) :=
  mul_sound (c:=b257) (c244 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c258 {x : Inputs} (h : Domain x) : b258.covers (v258 x) :=
  neg_exact (c:=b258) (c257 (x:=x) h) (by decide +kernel)
private theorem c259 {x : Inputs} (h : Domain x) : b259.covers (v259 x) :=
  add_exact (c:=b259) (c246 (x:=x) h) (c258 (x:=x) h) (by decide +kernel)
private theorem c260 {x : Inputs} (h : Domain x) : b260.covers (v260 x) :=
  mul_sound (c:=b260) (c236 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c261 {x : Inputs} (h : Domain x) : b261.covers (v261 x) :=
  neg_exact (c:=b261) (c260 (x:=x) h) (by decide +kernel)
private theorem c262 {x : Inputs} (h : Domain x) : b262.covers (v262 x) :=
  add_exact (c:=b262) (c235 (x:=x) h) (c261 (x:=x) h) (by decide +kernel)
private theorem c263 {x : Inputs} (h : Domain x) : b263.covers (v263 x) :=
  mul_sound (c:=b263) (c140 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c264 {x : Inputs} (h : Domain x) : b264.covers (v264 x) :=
  add_exact (c:=b264) (c259 (x:=x) h) (c263 (x:=x) h) (by decide +kernel)
private theorem c265 {x : Inputs} (h : Domain x) : b265.covers (v265 x) :=
  mul_sound (c:=b265) (c140 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c266 {x : Inputs} (h : Domain x) : b266.covers (v266 x) :=
  add_exact (c:=b266) (c262 (x:=x) h) (c265 (x:=x) h) (by decide +kernel)
private theorem c267 {x : Inputs} (h : Domain x) : b267.covers (v267 x) :=
  mul_sound (c:=b267) (c140 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c268 {x : Inputs} (h : Domain x) : b268.covers (v268 x) :=
  add_exact (c:=b268) (c253 (x:=x) h) (c267 (x:=x) h) (by decide +kernel)
private theorem c269 {x : Inputs} (h : Domain x) : b269.covers (v269 x) :=
  mul_sound (c:=b269) (c140 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c270 {x : Inputs} (h : Domain x) : b270.covers (v270 x) :=
  mul_sound (c:=b270) (c141 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c271 {x : Inputs} (h : Domain x) : b271.covers (v271 x) :=
  add_exact (c:=b271) (c266 (x:=x) h) (c270 (x:=x) h) (by decide +kernel)
private theorem c272 {x : Inputs} (h : Domain x) : b272.covers (v272 x) :=
  mul_sound (c:=b272) (c141 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c273 {x : Inputs} (h : Domain x) : b273.covers (v273 x) :=
  add_exact (c:=b273) (c268 (x:=x) h) (c272 (x:=x) h) (by decide +kernel)
private theorem c274 {x : Inputs} (h : Domain x) : b274.covers (v274 x) :=
  mul_sound (c:=b274) (c141 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c275 {x : Inputs} (h : Domain x) : b275.covers (v275 x) :=
  add_exact (c:=b275) (c269 (x:=x) h) (c274 (x:=x) h) (by decide +kernel)
private theorem c276 {x : Inputs} (h : Domain x) : b276.covers (v276 x) :=
  mul_sound (c:=b276) (c141 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c277 {x : Inputs} (h : Domain x) : b277.covers (v277 x) :=
  mul_sound (c:=b277) (c142 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c278 {x : Inputs} (h : Domain x) : b278.covers (v278 x) :=
  add_exact (c:=b278) (c273 (x:=x) h) (c277 (x:=x) h) (by decide +kernel)
private theorem c279 {x : Inputs} (h : Domain x) : b279.covers (v279 x) :=
  mul_sound (c:=b279) (c142 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c280 {x : Inputs} (h : Domain x) : b280.covers (v280 x) :=
  add_exact (c:=b280) (c275 (x:=x) h) (c279 (x:=x) h) (by decide +kernel)
private theorem c281 {x : Inputs} (h : Domain x) : b281.covers (v281 x) :=
  mul_sound (c:=b281) (c142 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c282 {x : Inputs} (h : Domain x) : b282.covers (v282 x) :=
  add_exact (c:=b282) (c276 (x:=x) h) (c281 (x:=x) h) (by decide +kernel)
private theorem c283 {x : Inputs} (h : Domain x) : b283.covers (v283 x) :=
  mul_sound (c:=b283) (c142 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c284 {x : Inputs} (h : Domain x) : b284.covers (v284 x) :=
  mul_sound (c:=b284) (c143 (x:=x) h) (c256 (x:=x) h) (by decide +kernel)
private theorem c285 {x : Inputs} (h : Domain x) : b285.covers (v285 x) :=
  add_exact (c:=b285) (c280 (x:=x) h) (c284 (x:=x) h) (by decide +kernel)
private theorem c286 {x : Inputs} (h : Domain x) : b286.covers (v286 x) :=
  mul_sound (c:=b286) (c143 (x:=x) h) (c259 (x:=x) h) (by decide +kernel)
private theorem c287 {x : Inputs} (h : Domain x) : b287.covers (v287 x) :=
  add_exact (c:=b287) (c282 (x:=x) h) (c286 (x:=x) h) (by decide +kernel)
private theorem c288 {x : Inputs} (h : Domain x) : b288.covers (v288 x) :=
  mul_sound (c:=b288) (c143 (x:=x) h) (c262 (x:=x) h) (by decide +kernel)
private theorem c289 {x : Inputs} (h : Domain x) : b289.covers (v289 x) :=
  add_exact (c:=b289) (c283 (x:=x) h) (c288 (x:=x) h) (by decide +kernel)
private theorem c290 {x : Inputs} (h : Domain x) : b290.covers (v290 x) :=
  mul_sound (c:=b290) (c143 (x:=x) h) (c253 (x:=x) h) (by decide +kernel)
private theorem c291 {x : Inputs} (h : Domain x) : b291.covers (v291 x) :=
  mul_sound (c:=b291) (c144 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c292 {x : Inputs} (h : Domain x) : b292.covers (v292 x) :=
  neg_exact (c:=b292) (c291 (x:=x) h) (by decide +kernel)
private theorem c293 {x : Inputs} (h : Domain x) : b293.covers (v293 x) :=
  add_exact (c:=b293) (c278 (x:=x) h) (c292 (x:=x) h) (by decide +kernel)
private theorem c294 {x : Inputs} (h : Domain x) : b294.covers (v294 x) :=
  mul_sound (c:=b294) (c147 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c295 {x : Inputs} (h : Domain x) : b295.covers (v295 x) :=
  neg_exact (c:=b295) (c294 (x:=x) h) (by decide +kernel)
private theorem c296 {x : Inputs} (h : Domain x) : b296.covers (v296 x) :=
  add_exact (c:=b296) (c285 (x:=x) h) (c295 (x:=x) h) (by decide +kernel)
private theorem c297 {x : Inputs} (h : Domain x) : b297.covers (v297 x) :=
  mul_sound (c:=b297) (c148 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c298 {x : Inputs} (h : Domain x) : b298.covers (v298 x) :=
  neg_exact (c:=b298) (c297 (x:=x) h) (by decide +kernel)
private theorem c299 {x : Inputs} (h : Domain x) : b299.covers (v299 x) :=
  add_exact (c:=b299) (c287 (x:=x) h) (c298 (x:=x) h) (by decide +kernel)
private theorem c300 {x : Inputs} (h : Domain x) : b300.covers (v300 x) :=
  mul_sound (c:=b300) (c149 (x:=x) h) (c290 (x:=x) h) (by decide +kernel)
private theorem c301 {x : Inputs} (h : Domain x) : b301.covers (v301 x) :=
  neg_exact (c:=b301) (c300 (x:=x) h) (by decide +kernel)
private theorem c302 {x : Inputs} (h : Domain x) : b302.covers (v302 x) :=
  add_exact (c:=b302) (c289 (x:=x) h) (c301 (x:=x) h) (by decide +kernel)
private theorem c303 {x : Inputs} (h : Domain x) : b303.covers (v303 x) :=
  mul_sound (c:=b303) (c144 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c304 {x : Inputs} (h : Domain x) : b304.covers (v304 x) :=
  neg_exact (c:=b304) (c303 (x:=x) h) (by decide +kernel)
private theorem c305 {x : Inputs} (h : Domain x) : b305.covers (v305 x) :=
  add_exact (c:=b305) (c271 (x:=x) h) (c304 (x:=x) h) (by decide +kernel)
private theorem c306 {x : Inputs} (h : Domain x) : b306.covers (v306 x) :=
  mul_sound (c:=b306) (c147 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c307 {x : Inputs} (h : Domain x) : b307.covers (v307 x) :=
  neg_exact (c:=b307) (c306 (x:=x) h) (by decide +kernel)
private theorem c308 {x : Inputs} (h : Domain x) : b308.covers (v308 x) :=
  add_exact (c:=b308) (c293 (x:=x) h) (c307 (x:=x) h) (by decide +kernel)
private theorem c309 {x : Inputs} (h : Domain x) : b309.covers (v309 x) :=
  mul_sound (c:=b309) (c148 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c310 {x : Inputs} (h : Domain x) : b310.covers (v310 x) :=
  neg_exact (c:=b310) (c309 (x:=x) h) (by decide +kernel)
private theorem c311 {x : Inputs} (h : Domain x) : b311.covers (v311 x) :=
  add_exact (c:=b311) (c296 (x:=x) h) (c310 (x:=x) h) (by decide +kernel)
private theorem c312 {x : Inputs} (h : Domain x) : b312.covers (v312 x) :=
  mul_sound (c:=b312) (c149 (x:=x) h) (c302 (x:=x) h) (by decide +kernel)
private theorem c313 {x : Inputs} (h : Domain x) : b313.covers (v313 x) :=
  neg_exact (c:=b313) (c312 (x:=x) h) (by decide +kernel)
private theorem c314 {x : Inputs} (h : Domain x) : b314.covers (v314 x) :=
  add_exact (c:=b314) (c299 (x:=x) h) (c313 (x:=x) h) (by decide +kernel)
private theorem c315 {x : Inputs} (h : Domain x) : b315.covers (v315 x) :=
  mul_sound (c:=b315) (c144 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c316 {x : Inputs} (h : Domain x) : b316.covers (v316 x) :=
  neg_exact (c:=b316) (c315 (x:=x) h) (by decide +kernel)
private theorem c317 {x : Inputs} (h : Domain x) : b317.covers (v317 x) :=
  add_exact (c:=b317) (c264 (x:=x) h) (c316 (x:=x) h) (by decide +kernel)
private theorem c318 {x : Inputs} (h : Domain x) : b318.covers (v318 x) :=
  mul_sound (c:=b318) (c147 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c319 {x : Inputs} (h : Domain x) : b319.covers (v319 x) :=
  neg_exact (c:=b319) (c318 (x:=x) h) (by decide +kernel)
private theorem c320 {x : Inputs} (h : Domain x) : b320.covers (v320 x) :=
  add_exact (c:=b320) (c305 (x:=x) h) (c319 (x:=x) h) (by decide +kernel)
private theorem c321 {x : Inputs} (h : Domain x) : b321.covers (v321 x) :=
  mul_sound (c:=b321) (c148 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c322 {x : Inputs} (h : Domain x) : b322.covers (v322 x) :=
  neg_exact (c:=b322) (c321 (x:=x) h) (by decide +kernel)
private theorem c323 {x : Inputs} (h : Domain x) : b323.covers (v323 x) :=
  add_exact (c:=b323) (c308 (x:=x) h) (c322 (x:=x) h) (by decide +kernel)
private theorem c324 {x : Inputs} (h : Domain x) : b324.covers (v324 x) :=
  mul_sound (c:=b324) (c149 (x:=x) h) (c314 (x:=x) h) (by decide +kernel)
private theorem c325 {x : Inputs} (h : Domain x) : b325.covers (v325 x) :=
  neg_exact (c:=b325) (c324 (x:=x) h) (by decide +kernel)
private theorem c326 {x : Inputs} (h : Domain x) : b326.covers (v326 x) :=
  add_exact (c:=b326) (c311 (x:=x) h) (c325 (x:=x) h) (by decide +kernel)
private theorem c327 {x : Inputs} (h : Domain x) : b327.covers (v327 x) :=
  mul_sound (c:=b327) (c144 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c328 {x : Inputs} (h : Domain x) : b328.covers (v328 x) :=
  neg_exact (c:=b328) (c327 (x:=x) h) (by decide +kernel)
private theorem c329 {x : Inputs} (h : Domain x) : b329.covers (v329 x) :=
  add_exact (c:=b329) (c256 (x:=x) h) (c328 (x:=x) h) (by decide +kernel)
private theorem c330 {x : Inputs} (h : Domain x) : b330.covers (v330 x) :=
  mul_sound (c:=b330) (c147 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c331 {x : Inputs} (h : Domain x) : b331.covers (v331 x) :=
  neg_exact (c:=b331) (c330 (x:=x) h) (by decide +kernel)
private theorem c332 {x : Inputs} (h : Domain x) : b332.covers (v332 x) :=
  add_exact (c:=b332) (c317 (x:=x) h) (c331 (x:=x) h) (by decide +kernel)
private theorem c333 {x : Inputs} (h : Domain x) : b333.covers (v333 x) :=
  mul_sound (c:=b333) (c148 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c334 {x : Inputs} (h : Domain x) : b334.covers (v334 x) :=
  neg_exact (c:=b334) (c333 (x:=x) h) (by decide +kernel)
private theorem c335 {x : Inputs} (h : Domain x) : b335.covers (v335 x) :=
  add_exact (c:=b335) (c320 (x:=x) h) (c334 (x:=x) h) (by decide +kernel)
private theorem c336 {x : Inputs} (h : Domain x) : b336.covers (v336 x) :=
  mul_sound (c:=b336) (c149 (x:=x) h) (c326 (x:=x) h) (by decide +kernel)
private theorem c337 {x : Inputs} (h : Domain x) : b337.covers (v337 x) :=
  neg_exact (c:=b337) (c336 (x:=x) h) (by decide +kernel)
private theorem c338 {x : Inputs} (h : Domain x) : b338.covers (v338 x) :=
  add_exact (c:=b338) (c323 (x:=x) h) (c337 (x:=x) h) (by decide +kernel)
private theorem c339 {x : Inputs} (h : Domain x) : b339.covers (v339 x) :=
  mul_sound (c:=b339) (c144 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c340 {x : Inputs} (h : Domain x) : b340.covers (v340 x) :=
  neg_exact (c:=b340) (c339 (x:=x) h) (by decide +kernel)
private theorem c341 {x : Inputs} (h : Domain x) : b341.covers (v341 x) :=
  mul_sound (c:=b341) (c147 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c342 {x : Inputs} (h : Domain x) : b342.covers (v342 x) :=
  neg_exact (c:=b342) (c341 (x:=x) h) (by decide +kernel)
private theorem c343 {x : Inputs} (h : Domain x) : b343.covers (v343 x) :=
  add_exact (c:=b343) (c329 (x:=x) h) (c342 (x:=x) h) (by decide +kernel)
private theorem c344 {x : Inputs} (h : Domain x) : b344.covers (v344 x) :=
  mul_sound (c:=b344) (c148 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c345 {x : Inputs} (h : Domain x) : b345.covers (v345 x) :=
  neg_exact (c:=b345) (c344 (x:=x) h) (by decide +kernel)
private theorem c346 {x : Inputs} (h : Domain x) : b346.covers (v346 x) :=
  add_exact (c:=b346) (c332 (x:=x) h) (c345 (x:=x) h) (by decide +kernel)
private theorem c347 {x : Inputs} (h : Domain x) : b347.covers (v347 x) :=
  mul_sound (c:=b347) (c149 (x:=x) h) (c338 (x:=x) h) (by decide +kernel)
private theorem c348 {x : Inputs} (h : Domain x) : b348.covers (v348 x) :=
  neg_exact (c:=b348) (c347 (x:=x) h) (by decide +kernel)
private theorem c349 {x : Inputs} (h : Domain x) : b349.covers (v349 x) :=
  add_exact (c:=b349) (c335 (x:=x) h) (c348 (x:=x) h) (by decide +kernel)
private theorem c350 {x : Inputs} (h : Domain x) : b350.covers (v350 x) :=
  mul_sound (c:=b350) (c65 (x:=x) h) (c68 (x:=x)) (by decide +kernel)
private theorem c351 {x : Inputs} : b351.covers (v351 x) :=
  const_exact (b:=b351) (n:=1) (d:=3) (by decide +kernel)
private theorem c352 {x : Inputs} (h : Domain x) : b352.covers (v352 x) :=
  mul_sound (c:=b352) (c63 (x:=x) h) (c351 (x:=x)) (by decide +kernel)
private theorem c353 {x : Inputs} (h : Domain x) : b353.covers (v353 x) :=
  mul_sound (c:=b353) (c61 (x:=x) h) (c83 (x:=x)) (by decide +kernel)
private theorem c354 {x : Inputs} : b354.covers (v354 x) :=
  const_exact (b:=b354) (n:=1) (d:=5) (by decide +kernel)
private theorem c355 {x : Inputs} (h : Domain x) : b355.covers (v355 x) :=
  mul_sound (c:=b355) (c65 (x:=x) h) (c351 (x:=x)) (by decide +kernel)
private theorem c356 {x : Inputs} (h : Domain x) : b356.covers (v356 x) :=
  mul_sound (c:=b356) (c63 (x:=x) h) (c83 (x:=x)) (by decide +kernel)
private theorem c357 {x : Inputs} (h : Domain x) : b357.covers (v357 x) :=
  mul_sound (c:=b357) (c61 (x:=x) h) (c354 (x:=x)) (by decide +kernel)
private theorem c358 {x : Inputs} (h : Domain x) : b358.covers (v358 x) :=
  mul_sound (c:=b358) (c31 (x:=x)) (c355 (x:=x) h) (by decide +kernel)
private theorem c359 {x : Inputs} (h : Domain x) : b359.covers (v359 x) :=
  mul_sound (c:=b359) (c31 (x:=x)) (c356 (x:=x) h) (by decide +kernel)
private theorem c360 {x : Inputs} (h : Domain x) : b360.covers (v360 x) :=
  mul_sound (c:=b360) (c31 (x:=x)) (c357 (x:=x) h) (by decide +kernel)
private theorem c361 {x : Inputs} : b361.covers (v361 x) :=
  const_exact (b:=b361) (n:=(-1)) (d:=6) (by decide +kernel)
private theorem c362 {x : Inputs} (h : Domain x) : b362.covers (v362 x) :=
  add_exact (c:=b362) (c352 (x:=x) h) (c358 (x:=x) h) (by decide +kernel)
private theorem c363 {x : Inputs} (h : Domain x) : b363.covers (v363 x) :=
  add_exact (c:=b363) (c353 (x:=x) h) (c359 (x:=x) h) (by decide +kernel)
private theorem c364 {x : Inputs} (h : Domain x) : b364.covers (v364 x) :=
  add_exact (c:=b364) (c354 (x:=x)) (c360 (x:=x) h) (by decide +kernel)
private theorem c365 {x : Inputs} (h : Domain x) : b365.covers (v365 x) :=
  mul_sound (c:=b365) (c256 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c366 {x : Inputs} (h : Domain x) : b366.covers (v366 x) :=
  mul_sound (c:=b366) (c259 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c367 {x : Inputs} (h : Domain x) : b367.covers (v367 x) :=
  mul_sound (c:=b367) (c262 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c368 {x : Inputs} (h : Domain x) : b368.covers (v368 x) :=
  mul_sound (c:=b368) (c253 (x:=x) h) (c350 (x:=x) h) (by decide +kernel)
private theorem c369 {x : Inputs} (h : Domain x) : b369.covers (v369 x) :=
  mul_sound (c:=b369) (c256 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c370 {x : Inputs} (h : Domain x) : b370.covers (v370 x) :=
  add_exact (c:=b370) (c366 (x:=x) h) (c369 (x:=x) h) (by decide +kernel)
private theorem c371 {x : Inputs} (h : Domain x) : b371.covers (v371 x) :=
  mul_sound (c:=b371) (c259 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c372 {x : Inputs} (h : Domain x) : b372.covers (v372 x) :=
  add_exact (c:=b372) (c367 (x:=x) h) (c371 (x:=x) h) (by decide +kernel)
private theorem c373 {x : Inputs} (h : Domain x) : b373.covers (v373 x) :=
  mul_sound (c:=b373) (c262 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c374 {x : Inputs} (h : Domain x) : b374.covers (v374 x) :=
  add_exact (c:=b374) (c368 (x:=x) h) (c373 (x:=x) h) (by decide +kernel)
private theorem c375 {x : Inputs} (h : Domain x) : b375.covers (v375 x) :=
  mul_sound (c:=b375) (c253 (x:=x) h) (c362 (x:=x) h) (by decide +kernel)
private theorem c376 {x : Inputs} (h : Domain x) : b376.covers (v376 x) :=
  mul_sound (c:=b376) (c256 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c377 {x : Inputs} (h : Domain x) : b377.covers (v377 x) :=
  add_exact (c:=b377) (c372 (x:=x) h) (c376 (x:=x) h) (by decide +kernel)
private theorem c378 {x : Inputs} (h : Domain x) : b378.covers (v378 x) :=
  mul_sound (c:=b378) (c259 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c379 {x : Inputs} (h : Domain x) : b379.covers (v379 x) :=
  add_exact (c:=b379) (c374 (x:=x) h) (c378 (x:=x) h) (by decide +kernel)
private theorem c380 {x : Inputs} (h : Domain x) : b380.covers (v380 x) :=
  mul_sound (c:=b380) (c262 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c381 {x : Inputs} (h : Domain x) : b381.covers (v381 x) :=
  add_exact (c:=b381) (c375 (x:=x) h) (c380 (x:=x) h) (by decide +kernel)
private theorem c382 {x : Inputs} (h : Domain x) : b382.covers (v382 x) :=
  mul_sound (c:=b382) (c253 (x:=x) h) (c363 (x:=x) h) (by decide +kernel)
private theorem c383 {x : Inputs} (h : Domain x) : b383.covers (v383 x) :=
  mul_sound (c:=b383) (c256 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c384 {x : Inputs} (h : Domain x) : b384.covers (v384 x) :=
  add_exact (c:=b384) (c379 (x:=x) h) (c383 (x:=x) h) (by decide +kernel)
private theorem c385 {x : Inputs} (h : Domain x) : b385.covers (v385 x) :=
  mul_sound (c:=b385) (c259 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c386 {x : Inputs} (h : Domain x) : b386.covers (v386 x) :=
  add_exact (c:=b386) (c381 (x:=x) h) (c385 (x:=x) h) (by decide +kernel)
private theorem c387 {x : Inputs} (h : Domain x) : b387.covers (v387 x) :=
  mul_sound (c:=b387) (c262 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c388 {x : Inputs} (h : Domain x) : b388.covers (v388 x) :=
  add_exact (c:=b388) (c382 (x:=x) h) (c387 (x:=x) h) (by decide +kernel)
private theorem c389 {x : Inputs} (h : Domain x) : b389.covers (v389 x) :=
  mul_sound (c:=b389) (c253 (x:=x) h) (c364 (x:=x) h) (by decide +kernel)
private theorem c390 {x : Inputs} (h : Domain x) : b390.covers (v390 x) :=
  mul_sound (c:=b390) (c256 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c391 {x : Inputs} (h : Domain x) : b391.covers (v391 x) :=
  add_exact (c:=b391) (c386 (x:=x) h) (c390 (x:=x) h) (by decide +kernel)
private theorem c392 {x : Inputs} (h : Domain x) : b392.covers (v392 x) :=
  mul_sound (c:=b392) (c259 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c393 {x : Inputs} (h : Domain x) : b393.covers (v393 x) :=
  add_exact (c:=b393) (c388 (x:=x) h) (c392 (x:=x) h) (by decide +kernel)
private theorem c394 {x : Inputs} (h : Domain x) : b394.covers (v394 x) :=
  mul_sound (c:=b394) (c262 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c395 {x : Inputs} (h : Domain x) : b395.covers (v395 x) :=
  add_exact (c:=b395) (c389 (x:=x) h) (c394 (x:=x) h) (by decide +kernel)
private theorem c396 {x : Inputs} (h : Domain x) : b396.covers (v396 x) :=
  mul_sound (c:=b396) (c253 (x:=x) h) (c361 (x:=x)) (by decide +kernel)
private theorem c397 {x : Inputs} (h : Domain x) : b397.covers (v397 x) :=
  mul_sound (c:=b397) (c144 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c398 {x : Inputs} (h : Domain x) : b398.covers (v398 x) :=
  neg_exact (c:=b398) (c397 (x:=x) h) (by decide +kernel)
private theorem c399 {x : Inputs} (h : Domain x) : b399.covers (v399 x) :=
  add_exact (c:=b399) (c384 (x:=x) h) (c398 (x:=x) h) (by decide +kernel)
private theorem c400 {x : Inputs} (h : Domain x) : b400.covers (v400 x) :=
  mul_sound (c:=b400) (c147 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c401 {x : Inputs} (h : Domain x) : b401.covers (v401 x) :=
  neg_exact (c:=b401) (c400 (x:=x) h) (by decide +kernel)
private theorem c402 {x : Inputs} (h : Domain x) : b402.covers (v402 x) :=
  add_exact (c:=b402) (c391 (x:=x) h) (c401 (x:=x) h) (by decide +kernel)
private theorem c403 {x : Inputs} (h : Domain x) : b403.covers (v403 x) :=
  mul_sound (c:=b403) (c148 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c404 {x : Inputs} (h : Domain x) : b404.covers (v404 x) :=
  neg_exact (c:=b404) (c403 (x:=x) h) (by decide +kernel)
private theorem c405 {x : Inputs} (h : Domain x) : b405.covers (v405 x) :=
  add_exact (c:=b405) (c393 (x:=x) h) (c404 (x:=x) h) (by decide +kernel)
private theorem c406 {x : Inputs} (h : Domain x) : b406.covers (v406 x) :=
  mul_sound (c:=b406) (c149 (x:=x) h) (c396 (x:=x) h) (by decide +kernel)
private theorem c407 {x : Inputs} (h : Domain x) : b407.covers (v407 x) :=
  neg_exact (c:=b407) (c406 (x:=x) h) (by decide +kernel)
private theorem c408 {x : Inputs} (h : Domain x) : b408.covers (v408 x) :=
  add_exact (c:=b408) (c395 (x:=x) h) (c407 (x:=x) h) (by decide +kernel)
private theorem c409 {x : Inputs} (h : Domain x) : b409.covers (v409 x) :=
  mul_sound (c:=b409) (c144 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c410 {x : Inputs} (h : Domain x) : b410.covers (v410 x) :=
  neg_exact (c:=b410) (c409 (x:=x) h) (by decide +kernel)
private theorem c411 {x : Inputs} (h : Domain x) : b411.covers (v411 x) :=
  add_exact (c:=b411) (c377 (x:=x) h) (c410 (x:=x) h) (by decide +kernel)
private theorem c412 {x : Inputs} (h : Domain x) : b412.covers (v412 x) :=
  mul_sound (c:=b412) (c147 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c413 {x : Inputs} (h : Domain x) : b413.covers (v413 x) :=
  neg_exact (c:=b413) (c412 (x:=x) h) (by decide +kernel)
private theorem c414 {x : Inputs} (h : Domain x) : b414.covers (v414 x) :=
  add_exact (c:=b414) (c399 (x:=x) h) (c413 (x:=x) h) (by decide +kernel)
private theorem c415 {x : Inputs} (h : Domain x) : b415.covers (v415 x) :=
  mul_sound (c:=b415) (c148 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c416 {x : Inputs} (h : Domain x) : b416.covers (v416 x) :=
  neg_exact (c:=b416) (c415 (x:=x) h) (by decide +kernel)
private theorem c417 {x : Inputs} (h : Domain x) : b417.covers (v417 x) :=
  add_exact (c:=b417) (c402 (x:=x) h) (c416 (x:=x) h) (by decide +kernel)
private theorem c418 {x : Inputs} (h : Domain x) : b418.covers (v418 x) :=
  mul_sound (c:=b418) (c149 (x:=x) h) (c408 (x:=x) h) (by decide +kernel)
private theorem c419 {x : Inputs} (h : Domain x) : b419.covers (v419 x) :=
  neg_exact (c:=b419) (c418 (x:=x) h) (by decide +kernel)
private theorem c420 {x : Inputs} (h : Domain x) : b420.covers (v420 x) :=
  add_exact (c:=b420) (c405 (x:=x) h) (c419 (x:=x) h) (by decide +kernel)
private theorem c421 {x : Inputs} (h : Domain x) : b421.covers (v421 x) :=
  mul_sound (c:=b421) (c144 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c422 {x : Inputs} (h : Domain x) : b422.covers (v422 x) :=
  neg_exact (c:=b422) (c421 (x:=x) h) (by decide +kernel)
private theorem c423 {x : Inputs} (h : Domain x) : b423.covers (v423 x) :=
  add_exact (c:=b423) (c370 (x:=x) h) (c422 (x:=x) h) (by decide +kernel)
private theorem c424 {x : Inputs} (h : Domain x) : b424.covers (v424 x) :=
  mul_sound (c:=b424) (c147 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c425 {x : Inputs} (h : Domain x) : b425.covers (v425 x) :=
  neg_exact (c:=b425) (c424 (x:=x) h) (by decide +kernel)
private theorem c426 {x : Inputs} (h : Domain x) : b426.covers (v426 x) :=
  add_exact (c:=b426) (c411 (x:=x) h) (c425 (x:=x) h) (by decide +kernel)
private theorem c427 {x : Inputs} (h : Domain x) : b427.covers (v427 x) :=
  mul_sound (c:=b427) (c148 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c428 {x : Inputs} (h : Domain x) : b428.covers (v428 x) :=
  neg_exact (c:=b428) (c427 (x:=x) h) (by decide +kernel)
private theorem c429 {x : Inputs} (h : Domain x) : b429.covers (v429 x) :=
  add_exact (c:=b429) (c414 (x:=x) h) (c428 (x:=x) h) (by decide +kernel)
private theorem c430 {x : Inputs} (h : Domain x) : b430.covers (v430 x) :=
  mul_sound (c:=b430) (c149 (x:=x) h) (c420 (x:=x) h) (by decide +kernel)
private theorem c431 {x : Inputs} (h : Domain x) : b431.covers (v431 x) :=
  neg_exact (c:=b431) (c430 (x:=x) h) (by decide +kernel)
private theorem c432 {x : Inputs} (h : Domain x) : b432.covers (v432 x) :=
  add_exact (c:=b432) (c417 (x:=x) h) (c431 (x:=x) h) (by decide +kernel)
private theorem c433 {x : Inputs} (h : Domain x) : b433.covers (v433 x) :=
  mul_sound (c:=b433) (c144 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c434 {x : Inputs} (h : Domain x) : b434.covers (v434 x) :=
  neg_exact (c:=b434) (c433 (x:=x) h) (by decide +kernel)
private theorem c435 {x : Inputs} (h : Domain x) : b435.covers (v435 x) :=
  add_exact (c:=b435) (c365 (x:=x) h) (c434 (x:=x) h) (by decide +kernel)
private theorem c436 {x : Inputs} (h : Domain x) : b436.covers (v436 x) :=
  mul_sound (c:=b436) (c147 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c437 {x : Inputs} (h : Domain x) : b437.covers (v437 x) :=
  neg_exact (c:=b437) (c436 (x:=x) h) (by decide +kernel)
private theorem c438 {x : Inputs} (h : Domain x) : b438.covers (v438 x) :=
  add_exact (c:=b438) (c423 (x:=x) h) (c437 (x:=x) h) (by decide +kernel)
private theorem c439 {x : Inputs} (h : Domain x) : b439.covers (v439 x) :=
  mul_sound (c:=b439) (c148 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c440 {x : Inputs} (h : Domain x) : b440.covers (v440 x) :=
  neg_exact (c:=b440) (c439 (x:=x) h) (by decide +kernel)
private theorem c441 {x : Inputs} (h : Domain x) : b441.covers (v441 x) :=
  add_exact (c:=b441) (c426 (x:=x) h) (c440 (x:=x) h) (by decide +kernel)
private theorem c442 {x : Inputs} (h : Domain x) : b442.covers (v442 x) :=
  mul_sound (c:=b442) (c149 (x:=x) h) (c432 (x:=x) h) (by decide +kernel)
private theorem c443 {x : Inputs} (h : Domain x) : b443.covers (v443 x) :=
  neg_exact (c:=b443) (c442 (x:=x) h) (by decide +kernel)
private theorem c444 {x : Inputs} (h : Domain x) : b444.covers (v444 x) :=
  add_exact (c:=b444) (c429 (x:=x) h) (c443 (x:=x) h) (by decide +kernel)
private theorem c445 {x : Inputs} (h : Domain x) : b445.covers (v445 x) :=
  mul_sound (c:=b445) (c144 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c446 {x : Inputs} (h : Domain x) : b446.covers (v446 x) :=
  neg_exact (c:=b446) (c445 (x:=x) h) (by decide +kernel)
private theorem c447 {x : Inputs} (h : Domain x) : b447.covers (v447 x) :=
  mul_sound (c:=b447) (c147 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c448 {x : Inputs} (h : Domain x) : b448.covers (v448 x) :=
  neg_exact (c:=b448) (c447 (x:=x) h) (by decide +kernel)
private theorem c449 {x : Inputs} (h : Domain x) : b449.covers (v449 x) :=
  add_exact (c:=b449) (c435 (x:=x) h) (c448 (x:=x) h) (by decide +kernel)
private theorem c450 {x : Inputs} (h : Domain x) : b450.covers (v450 x) :=
  mul_sound (c:=b450) (c148 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c451 {x : Inputs} (h : Domain x) : b451.covers (v451 x) :=
  neg_exact (c:=b451) (c450 (x:=x) h) (by decide +kernel)
private theorem c452 {x : Inputs} (h : Domain x) : b452.covers (v452 x) :=
  add_exact (c:=b452) (c438 (x:=x) h) (c451 (x:=x) h) (by decide +kernel)
private theorem c453 {x : Inputs} (h : Domain x) : b453.covers (v453 x) :=
  mul_sound (c:=b453) (c149 (x:=x) h) (c444 (x:=x) h) (by decide +kernel)
private theorem c454 {x : Inputs} (h : Domain x) : b454.covers (v454 x) :=
  neg_exact (c:=b454) (c453 (x:=x) h) (by decide +kernel)
private theorem c455 {x : Inputs} (h : Domain x) : b455.covers (v455 x) :=
  add_exact (c:=b455) (c441 (x:=x) h) (c454 (x:=x) h) (by decide +kernel)
private theorem c456 {x : Inputs} (h : Domain x) : b456.covers (v456 x) :=
  mul_sound (c:=b456) (c144 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c457 {x : Inputs} (h : Domain x) : b457.covers (v457 x) :=
  neg_exact (c:=b457) (c456 (x:=x) h) (by decide +kernel)
private theorem c458 {x : Inputs} (h : Domain x) : b458.covers (v458 x) :=
  mul_sound (c:=b458) (c147 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c459 {x : Inputs} (h : Domain x) : b459.covers (v459 x) :=
  neg_exact (c:=b459) (c458 (x:=x) h) (by decide +kernel)
private theorem c460 {x : Inputs} (h : Domain x) : b460.covers (v460 x) :=
  add_exact (c:=b460) (c446 (x:=x) h) (c459 (x:=x) h) (by decide +kernel)
private theorem c461 {x : Inputs} (h : Domain x) : b461.covers (v461 x) :=
  mul_sound (c:=b461) (c148 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c462 {x : Inputs} (h : Domain x) : b462.covers (v462 x) :=
  neg_exact (c:=b462) (c461 (x:=x) h) (by decide +kernel)
private theorem c463 {x : Inputs} (h : Domain x) : b463.covers (v463 x) :=
  add_exact (c:=b463) (c449 (x:=x) h) (c462 (x:=x) h) (by decide +kernel)
private theorem c464 {x : Inputs} (h : Domain x) : b464.covers (v464 x) :=
  mul_sound (c:=b464) (c149 (x:=x) h) (c455 (x:=x) h) (by decide +kernel)
private theorem c465 {x : Inputs} (h : Domain x) : b465.covers (v465 x) :=
  neg_exact (c:=b465) (c464 (x:=x) h) (by decide +kernel)
private theorem c466 {x : Inputs} (h : Domain x) : b466.covers (v466 x) :=
  add_exact (c:=b466) (c452 (x:=x) h) (c465 (x:=x) h) (by decide +kernel)
private theorem c467 {x : Inputs} (h : Domain x) : b467.covers (v467 x) :=
  mul_sound (c:=b467) (c3 (x:=x) h) (c466 (x:=x) h) (by decide +kernel)
private theorem c468 {x : Inputs} (h : Domain x) : b468.covers (v468 x) :=
  add_exact (c:=b468) (c463 (x:=x) h) (c467 (x:=x) h) (by decide +kernel)
private theorem c469 {x : Inputs} (h : Domain x) : b469.covers (v469 x) :=
  mul_sound (c:=b469) (c3 (x:=x) h) (c468 (x:=x) h) (by decide +kernel)
private theorem c470 {x : Inputs} (h : Domain x) : b470.covers (v470 x) :=
  add_exact (c:=b470) (c460 (x:=x) h) (c469 (x:=x) h) (by decide +kernel)
private theorem c471 {x : Inputs} (h : Domain x) : b471.covers (v471 x) :=
  mul_sound (c:=b471) (c3 (x:=x) h) (c470 (x:=x) h) (by decide +kernel)
private theorem c472 {x : Inputs} (h : Domain x) : b472.covers (v472 x) :=
  add_exact (c:=b472) (c457 (x:=x) h) (c471 (x:=x) h) (by decide +kernel)
private theorem c473 {x : Inputs} (h : Domain x) : b473.covers (v473 x) :=
  mul_sound (c:=b473) (c3 (x:=x) h) (c349 (x:=x) h) (by decide +kernel)
private theorem c474 {x : Inputs} (h : Domain x) : b474.covers (v474 x) :=
  add_exact (c:=b474) (c346 (x:=x) h) (c473 (x:=x) h) (by decide +kernel)
private theorem c475 {x : Inputs} (h : Domain x) : b475.covers (v475 x) :=
  mul_sound (c:=b475) (c3 (x:=x) h) (c474 (x:=x) h) (by decide +kernel)
private theorem c476 {x : Inputs} (h : Domain x) : b476.covers (v476 x) :=
  add_exact (c:=b476) (c343 (x:=x) h) (c475 (x:=x) h) (by decide +kernel)
private theorem c477 {x : Inputs} (h : Domain x) : b477.covers (v477 x) :=
  mul_sound (c:=b477) (c3 (x:=x) h) (c476 (x:=x) h) (by decide +kernel)
private theorem c478 {x : Inputs} (h : Domain x) : b478.covers (v478 x) :=
  add_exact (c:=b478) (c340 (x:=x) h) (c477 (x:=x) h) (by decide +kernel)
private theorem c479 {x : Inputs} (h : Domain x) : b479.covers (v479 x) :=
  inv_exact (c:=b479) (c478 (x:=x) h) (by decide +kernel)
private theorem c480 {x : Inputs} (h : Domain x) : b480.covers (v480 x) :=
  mul_sound (c:=b480) (c472 (x:=x) h) (c479 (x:=x) h) (by decide +kernel)
private theorem c481 {x : Inputs} (h : Domain x) : b481.covers (v481 x) :=
  mul_sound (c:=b481) (c340 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c482 {x : Inputs} (h : Domain x) : b482.covers (v482 x) :=
  mul_sound (c:=b482) (c343 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c483 {x : Inputs} (h : Domain x) : b483.covers (v483 x) :=
  mul_sound (c:=b483) (c346 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c484 {x : Inputs} (h : Domain x) : b484.covers (v484 x) :=
  mul_sound (c:=b484) (c349 (x:=x) h) (c480 (x:=x) h) (by decide +kernel)
private theorem c485 {x : Inputs} (h : Domain x) : b485.covers (v485 x) :=
  mul_sound (c:=b485) (c31 (x:=x)) (c481 (x:=x) h) (by decide +kernel)
private theorem c486 {x : Inputs} (h : Domain x) : b486.covers (v486 x) :=
  mul_sound (c:=b486) (c31 (x:=x)) (c482 (x:=x) h) (by decide +kernel)
private theorem c487 {x : Inputs} (h : Domain x) : b487.covers (v487 x) :=
  mul_sound (c:=b487) (c31 (x:=x)) (c483 (x:=x) h) (by decide +kernel)
private theorem c488 {x : Inputs} (h : Domain x) : b488.covers (v488 x) :=
  mul_sound (c:=b488) (c31 (x:=x)) (c484 (x:=x) h) (by decide +kernel)
private theorem c489 {x : Inputs} (h : Domain x) : b489.covers (v489 x) :=
  add_exact (c:=b489) (c457 (x:=x) h) (c485 (x:=x) h) (by decide +kernel)
private theorem c490 {x : Inputs} (h : Domain x) : b490.covers (v490 x) :=
  add_exact (c:=b490) (c460 (x:=x) h) (c486 (x:=x) h) (by decide +kernel)
private theorem c491 {x : Inputs} (h : Domain x) : b491.covers (v491 x) :=
  add_exact (c:=b491) (c463 (x:=x) h) (c487 (x:=x) h) (by decide +kernel)
private theorem c492 {x : Inputs} (h : Domain x) : b492.covers (v492 x) :=
  add_exact (c:=b492) (c466 (x:=x) h) (c488 (x:=x) h) (by decide +kernel)
private theorem c493 {x : Inputs} (h : Domain x) : b493.covers (v493 x) :=
  mul_sound (c:=b493) (c130 (x:=x) h) (c492 (x:=x) h) (by decide +kernel)
private theorem c494 {x : Inputs} (h : Domain x) : b494.covers (v494 x) :=
  add_exact (c:=b494) (c491 (x:=x) h) (c493 (x:=x) h) (by decide +kernel)
private theorem c495 {x : Inputs} (h : Domain x) : b495.covers (v495 x) :=
  mul_sound (c:=b495) (c130 (x:=x) h) (c494 (x:=x) h) (by decide +kernel)
private theorem c496 {x : Inputs} (h : Domain x) : b496.covers (v496 x) :=
  add_exact (c:=b496) (c490 (x:=x) h) (c495 (x:=x) h) (by decide +kernel)
private theorem c497 {x : Inputs} (h : Domain x) : b497.covers (v497 x) :=
  mul_sound (c:=b497) (c130 (x:=x) h) (c496 (x:=x) h) (by decide +kernel)
private theorem c498 {x : Inputs} (h : Domain x) : b498.covers (v498 x) :=
  add_exact (c:=b498) (c489 (x:=x) h) (c497 (x:=x) h) (by decide +kernel)
theorem sign {x : Inputs} (h : Domain x) : 0<v498 x :=
  positive_of_box (c498 h) (by decide +kernel)
end End1
noncomputable def value (x : Inputs) := v498 x
theorem left  {x : Inputs} (h : End0.Domain x) : value x < 0 := End0.sign h
theorem right {x : Inputs} (h : End1.Domain x) : 0 < value x := End1.sign h
end Contact
end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.left
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.right
