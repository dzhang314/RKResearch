# The coprime two-dimensional DIRK14 case cannot have seven earlier signed stages

**Scoped conclusion.** Take the same real width-20, order-14 \(M_6\)
rank, reverse visibility, full fourth, nonzero quartic and actual
grade-eight model-origin hypotheses as in the saturated proof, but
\(\dim U_f=2\). Let the canonical fourth-grade vector have the form
\(\mathbf f=B(C)\mathbf h\), where \(\mathbf h\perp U_f\) is the
escaping forward generator and \(B\) has degree at most one. Let \(P\)
be its quartic profile (1) of the saturated argument. If \(B\) and
\(P\) are coprime, then at most six distinct off-core signed abscissae
can have occurred before the proper clean stage at \(r\).

This excludes the late placements with seven or eight earlier signed
abscissae in all three weighted-core alternatives. It leaves earlier
placements and a multiplier sharing a root with \(P\) open. No
unrestricted stage bound changes. The proof is a written deduction
sharing the exact determinant of the saturated proof, not a new Lean
certificate.

## 1. Earn the actual earlier trace

We use the anchored \(M_6\) bands, the weighted-core alternatives and
the grade-eight separation, at their original scope allowing
\(\dim U_f=2\). The silent-core theorem permits taking \(B(\tau)\ne0\).
The grades six and seven pure bands are
\[
 F_j=U_f+\{L(C)\mathbf h:\deg L\le j-3\},
 \qquad j=6,7.
 \tag{1}
\]
At grade eight a defect that vanishes at \(r\) has the same form with
\(\deg L\le5\), plus a vector supported at \(\tau\). In the standard
zero-coupling case use the earlier single-support exclusion first;
in the survivors the localized eighth-grade vector exists. The
grade-six and grade-seven defects vanish at the literal clean origin
and \(r\). The clean origin precedes \(r\) by the original nonzero
clean-to-clean cardinal integral. Write \(H,K_r,J,G=JK_r\) as in the
saturated proof, with \(K_r=H/((X-r)H'(r))\).

At any off-core row with nonzero signed coordinate \(q_i\), the
actual relation \(B(c_i)h_i=P(c_i)\) and coprimality give
\(B(c_i)\ne0\). All such coordinates at the same abscissa have
the same value of \(\mathbf h\), and \(U_f\) is pointwise zero
on them. For the latter, multiply any localized \(\mathbf u\in U_f\)
by the reflected cubic \(\mathbf d\). The product is localized
in \(M_7^0=U_r+\mathbf q\mathcal P_4(C)\), hence in \(U_r\)
by comparison on the other live abscissae. Off \(\tau\),
\(\mathbf d\) is a nonzero scalar multiple of \(\mathbf q\).
Since the full grade-seven trace off \(\tau\) is the entire
coordinate space there, spanned by the unit, \(U_f\) and the
escaping generator, there can be at most one signed row at each
off-core abscissa. Every other off-core unweighted row with zero
signed entry is its own invariant coordinate axis, by the local
criterion. The remaining off-core weighted rows with zero signed
entry are the two cleans and the literal last stage, by the
anchored rank reduction. These are disjoint physical supports.

The earlier \(\tau\)-coordinates, modulo the restriction of
\(U_f\), form exactly a line. Here is a common proof independent
of the degree of \(B\). On a weighted coordinate every invariant
vector vanishes: a localized invariant vector has its ordinary
weighted product in \(M_4=\mathbf d\mathcal P_1(C)\), where
localization forces zero by the other live abscissae. In either
standard case, the weighted zero-head row consequently has both
zero invariant part and zero head (since \(B(\tau)\ne0\)).
It is strictly after \(r\), because the actual
\(A\mathbf e_r\) entry there is \(G(\tau)\ne0\). Its reverse
core coordinate is nonzero. In the hard case, the original
chronology puts two weighted nonzero reverse coordinates
after \(r\). Therefore the degree-seven local trace
\(\mathbf w^\perp=\operatorname{span}(\mathbf1,U_f,\mathbf h)\)
on the whole \(\tau\)-fibre restricts surjectively onto the
earlier \(\tau\)-coordinates: any vector on them extends using
an omitted coordinate with nonzero \(w_i\). The earlier quotient
is thus spanned by the restrictions of the unit and \(\mathbf h\).
Triangularity of the clean column, with model \(G\), gives a
linear dependence between these two classes, with nonzero unit
coefficient \(G(\tau)\).

On the other hand, their combination
\((P(\tau)\mathbf1-\mathbf f)|_\tau/P(\tau)\), extended by zero
off \(\tau\), is the actual localized exceptional cardinal modulo
grade-six defects and the terminal axis. To verify this, it kills
the localized reverse invariant vector and \(\mathbf q\) by
the identity \((\mathbf f-P(\mathbf c))\odot\mathbf d\in U_r\)
and the zero-sum property of \(U_r\). Thus it belongs to
\(E_6+\mathbb R\mathbf e_s\). Its ordinary mass is the calibrated
Lobatto mass at \(\tau\). The moments against
\(b(1-c)\mathcal P_6(c)\) identify its scalar polynomial as \(K_\tau\)
by positive definiteness of the weighted integral, as in the
zero-coupling proof at saturation. Since the terminal column
of \(A\) vanishes, applying \(A\) at \(r\) gives \(JK_\tau(r)\ne0\).
If the combination were zero in the earlier quotient, one could
replace it by an element of \(U_f\) on the entire initial segment,
localizing the replacement to \(\tau\). Its \(A\)-image at \(r\)
would vanish. This proves the line claim. In any coordinate on
that line, let \(\xi,\eta\) be the images of the unit and \(\mathbf h\).
The two cardinal arguments give
\[
                  \eta\ne0,\qquad P(\tau)\xi-B(\tau)\eta\ne0 .
 \tag{2}
\]
No division by \(\xi\) is allowed.

## 2. Multiply by the quartic multiplier, not by a guessed donor value

Let \(x_1,\ldots,x_n\) be the distinct earlier signed abscissae
and put \(N(X)\coloneqq\prod_j(X-x_j)\). The true grade-seven
column \(A\mathbf e_r\) has the form \(G(\mathbf c)+\mathbf u+
Q_r(C)\mathbf h\), with \(\mathbf u\in U_f\) and
\(\deg Q_r\le4\). At a signed row, multiplying its value by \(B\)
gives the polynomial \(BG+PQ_r\). This polynomial has degree
at most eight, vanishes at all \(x_j\), and is not zero since
\(B(y)G(y)\ne0\) at each of the four roots \(y\) of \(P\).
Thus \(n\le8\).

Suppose \(n=7\) or \(8\), and put \(m=n-1\). We seek an actual
grade-\(m\) relation that vanishes on the physical initial segment.
First find polynomials with
\[
 \begin{split}
   &\deg R\le m,\qquad \deg L\le m-3,\qquad PL-BR=N,\\
   &R(0)=R(r)=0,\qquad \xi R(\tau)=\eta L(\tau).
 \end{split}
 \tag{3}
\]
The map \((R,L)\mapsto PL-BR\) surjects onto the polynomials
of degree at most \(m+1\). Indeed, its kernel consists exactly
of \((PZ,BZ)\) with \(\deg Z\le m-4\) by coprimality. Its
rank is \((m+1)+(m-2)-(m-3)=m+2\), the full target dimension.
Adjust \(Z\) at \(0,r,\tau\) to achieve the three conditions:
the respective coefficients are \(P(0),P(r),\xi P(\tau)-\eta B(\tau)\),
all nonzero. This does not require \(B(0)\) or \(B(r)\) to
be nonzero. The interpolation takes degree at most two.

For \(m=7\), one more kernel adjustment with \(Z\) proportional
to \(H/P\) can arrange \(JR(r)=0\), since \(H/P\) vanishes at
\(0,r,\tau\) and \(JH(r)=-H'(r)JG(r)\ne0\).
In either grade, correct
\(R(\mathbf c)-L(C)\mathbf h\) by an actual member of \(U_f\)
to vanish on all the coordinates in the initial segment:
(3) gives zero at the cleans, at signed rows where \(B(x_j)\ne0\),
and in the earlier exceptional quotient. The remaining coordinates
are actual invariant axes. By (1) the corrected field has model
\(R\) at grade \(m\). Apply the original \(A\), which preserves
prefix vanishing. For \(m=6\), evaluating at \(r\) gives
\(JR(r)=0\) directly. For \(m=7\) the arranged value says the
eighth-grade defect at \(r\) is zero, as needed for separation.

On the signed rows the image has model \(JR\) plus a multiple
of \(\mathbf h\) of degree at most \(m-2\), so after
multiplication by \(B\) both columns give
\[
       BJR+PQ=N V,\qquad BG+P Q_r=N w,\qquad
                  \deg V\le1,\quad \deg w\le8-n .
 \tag{4}
\]
At a root \(y\) of \(P\), these imply \(JR(y)=-V(y)R(y)\)
and \(w(y)R(y)=-G(y)\). At \(\tau\), the second of (4)
also gives \(w(\tau)R(\tau)=-G(\tau)\): the column has zero
prior physical values, hence \(\xi G(\tau)+\eta Q_r(\tau)=0\),
and \(N(\tau)=R(\tau)(P(\tau)\xi/\eta-B(\tau))\) by (3).
The identical argument gives \(JR(\tau)=-V(\tau)R(\tau)\)
when \(m=6\). For \(m=7\), there is an eighth-grade localized
term at \(\tau\), so this last identity is **not** asserted.

## 3. The same fixed determinant closes both placements

The equations now match those of the saturated proof exactly,
with one greater number of preceding signed rows. In both cases
\(wR+G\) vanishes at zero and at all the proper roots of \(D\)
other than \(r\), and has degree at most seven. Thus
\(wR+G=tK_r\) with \(t\) affine and \(t(r)=G(r)\).

* For \(n=8\), \(w\) is constant. Integration of this identity,
  with \(JR(r)=0\), makes \(JG/G\) affine on the four roots
  of \(P\), just as in the final position of the saturated
  proof. Multiply by \(X-\tau\) to obtain a quadratic numerator
  and affine denominator on the five fixed samples.
* For \(n=7\), put \(\ell=-V\). The relation
  \(JR-\ell R=dH\) follows from its seven roots. Here \(d\ne0\)
  by the root multiplicity argument at \(0,r\). This is
  precisely (6) in the saturated proof; apply (7)–(8) there
  using the new \(wR+G=tK_r\). Again \(JG/G\) has a quadratic
  numerator and nonzero affine denominator on the five samples.

Both contradict the same \(5\times5\) determinant, equal to
486 modulo 1361 at its collecting residue. No conditions on
the ordinary weights of signed rows or on the order of
numerical abscissae were used. In particular, a signed row may
repeat the numerical origin or \(r\); counting its own physical
equation in (3)–(4) handles those repeats.

## Dependencies and remaining work

The same source revision and mathematical bundles as the
saturated proof apply: use the anchored bands (including the
grade-six and grade-seven exact forms, not an assumed exact
grade-five band), the silent-head and weighted distribution
theorems, hard chronology for its two later reverse coordinates,
and the eighth-grade tail for localized separation. On the
standard branches the two-cardinal proof above does not use
hard chronology. The only arithmetic dependency is the same
sealed generator for the fixed five-point determinant. No
previous physical-stage window is imported.

This is a late-placement obstruction only. For the coprime
multiplier with at most six earlier signed abscissae, the same
algebra leaves higher-degree quotients in (4) and does not
force this determinant to vanish. If \(B\) shares a root
with \(P\), removing \(B(y)\) at that sample is invalid,
and multiple signed rows may share that abscissa. Neither
case is treated here.
