# Original real DIRK14 width 19: the E8 to E9 double gain is impossible

**Result.** No real ordinary lower-triangular order-14 tableau
on 19 physical stages has the original rank sequence
\[
  (\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19).
\]
This is the complete original \(M_5\) placement, not a statement
that all other placements are impossible or an improved
unrestricted real stage count.

A grade is tree size minus one. The
[original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
§§1–2 derives from this actual rank shape the true \(C(2)\),
two literal endpoints, \(c_s=1,\ Ae_s=0,\ b_s\ne0,\ e_s\in E_7\),
exact first two reflected mates, ordinary/pure \(E_8\) strip,
and \(M_j=\operatorname{Ann}E_{13-j}\) with terminal-zero \(M_7^0\).
Its genuine rank tuple at these last signed grades is
\[
  (\dim M_3,\ldots,\dim M_7^0)=(1,2,4,5,6).
\]
Take actual maximal clock-invariant subspaces \(U_r\subset M_6\)
and \(U_f\subset F_6\), and write \(k=\dim U_r,\ z=\dim U_f\).
The same source gives \(k\le3,\ z\le2\) before the M5-specific
exit. There are no sign restrictions on the raw \(b_i\), no
assumption that repeated numeric clocks are single rows, and
no generic equality between a numerical \(C\)-closure and a
true higher grade.

* **\(k=3\):** The [three reverse cores](../dirk14-m5-reverse-three-core-exclusion/README.md)
  are excluded by the true signed grade-five quotient bank.
  Here \(M_5=U_r+q\), not \(U_r\); this is the M5-specific exit.
* **\(k=0\):** The actual \(M_6=q\mathcal P_4,\ M_7^0=q\mathcal P_5\)
  and original low strip give the hypotheses of the
  [complete core-free proof](../dirk14-m5-corefree-complete/README.md),
  for both constant and affine true reflected factors.
* **\(k=1,2,\ z=0\):** If the numerical \(q\) pools are zero,
  each raw supported \(q\)-block has nonzero \(qw\) pool: otherwise
  its restriction annihilates the local trace \(1,w,U_f\) and
  lies in \(U_r\), contrary to the local choice of \(q\).
  The true \(q\mathcal P_{5-k}\) versus \(w\mathcal P_4\)
  pairing forces at least \(11-k>7\) such blocks. Meanwhile
  the localized terminal identity paired with \(q\) forces
  its head factor \(S=0\), since \(\deg S\le5\). With \(U_f=0\)
  this gives \(e_s=G(c)\) (\(G=xL'_7/56\)), so a \(q\)-active
  nonterminal block has clock among the seven roots of \(G\).
  This contradiction also guards numeric \(1\) repetitions:
  the literal terminal is \(q\)-silent and \(G(1)=1\).
  With nonzero numerical \(q\), the
  [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md)
  excludes at least ten head labels (in particular \(k=1\))
  and reduces \(k=2\) to the exact nine-head case.
  The [two-reverse zero-forward proof](../dirk14-m5-two-reverse-zero-forward-exclusion/README.md)
  closes both actual \(M_4\) flags there, with no \(f_5=3\)
  assumption.
* **\(k,z\in\{1,2\}\):** Use the four complete physical
  rank-cell proofs, each on the original M5 bands:
  [(1,1)](../dirk14-m5-one-one-original-complete/README.md),
  [(1,2)](../dirk14-m5-one-reverse-two-forward-original-complete/README.md),
  [(2,1)](../dirk14-m5-two-reverse-one-forward-complete/README.md),
  and [(2,2)](../dirk14-m5-two-two-original-complete/README.md).
  The actual binding of the conditional (2,1) interface is
  the displayed rank tuple and original §§1–2, not any
  normalization of an arbitrary width-19 tableau.

This exhausts the original rank placement. The (1,2) argument is
the corrected version: its grade-eight debit and fixed/generic
matched replacements do not use the historical second-primitive
assertion or its rank-50 consequence. No old staging assumption,
withdrawn exclusion, or unidentified numerical profile is an
additional premise here.

`bash replay.sh` pins the six principal endpoints and three
subsidiary mathematical leaves, checks their full local manifests,
and performs the finite rank/pool dispatch. The exact solver and
scalar proof receipts remain in those endpoints. This is a written
mathematical join, not a new native Lean theorem or whole-width
exclusion.
