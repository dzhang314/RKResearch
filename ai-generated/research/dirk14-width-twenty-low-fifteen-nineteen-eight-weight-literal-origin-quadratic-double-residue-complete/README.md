# The repeated-root quadratic residue at nineteen is excluded

Work in the normalized real width-twenty DIRK14 seven-pair
chart \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\) with eight
ordinary physical weights and the literal first class
weighted. Write \(W_\theta=J_7+\theta J_6\) for its
seven-root proper hull.

**Theorem.** No tableau in this chart has a place over 19
with integral parameter and
\(\bar\theta^2+14\bar\theta+8=0\).
This is the unique quadratic residue pair with a repeated
proper root in the
[quadratic transport census](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-transitive/README.md).
The [both-selected](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-both-early/README.md)
and [one-selected](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-one-selected/README.md)
proofs deal with placements with both or one actual lift
among the first five. We prove the neither-selected case
here. There is no Galois group condition. Other square-free
quadratic residues, general algebraic parameters, and
the unrestricted real DIRK14 interval \(20\)–\(21\) are
not consequences of this result.

## 1. An exact critical-field quotient

Let \(G=J_7,\ J=J_6,\ \ell=\operatorname{lc}G\), and put
\(C=G'J-GJ'\).
In the rational degree-twelve field of a root \(s_*\)
of the primitive polynomial of \(C\), set
\[
     \theta_*=-G(s_*)/J(s_*),\qquad
     U_*=\frac{W_{\theta_*}}{\ell(x-s_*)^2},\qquad
     P_*=xU_*,\qquad v=xJ.
\tag{1}
\]
The exact arithmetic checks the critical polynomial's
irreducibility, nonzero denominator, and exact monic
quintic quotient in (1).
Here and below \(\ell\) is the leading coefficient of
\(G\), not the leading coefficient of the normalized
monic quintic.

The exact identity used is
\[
      \mathcal J(xP_*)-c_*\mathcal JP_*-k_*v=L_*U_*.
\tag{2}
\]
Here is a finite rational-field specification of the
witness, including the quotient \(L_*\).
Reduce \(\mathcal JP_*,\mathcal J(xP_*),v\)
modulo \(U_*\) to coefficient vectors \(A,B,V\).
Choose the first \(i<j\) with
\(\Delta=A_iV_j-A_jV_i\ne0\) and set
\[
 c_*=(B_iV_j-B_jV_i)/\Delta,\qquad
 k_*=(A_iB_j-A_jB_i)/\Delta .
\]
For the numerator polynomial in (2) let \(m_i\) be
its degree-\(i\) coefficient, and write
\(U_*=x^5+u_4x^4+u_3x^3+u_2x^2+\cdots\).
The quotient coefficients from degree three to zero are
\(m_8,\ m_7-u_4L_3,\ m_6-u_4L_2-u_3L_3,\ 
m_5-u_4L_1-u_3L_2-u_2L_3\), respectively.
Both modes check the whole polynomial identity, not
merely a comparison at the modular roots. The standard
mode checks the remainder vectors against the two
witness coefficients; the direct mode checks the
three-row minors and the exact division.

## 2. The chosen place and the moving quintic

Extend the given place to the actual splitting field
of \(W_\theta\), and henselize. A residue representative
is \(\bar\theta=2+u\) with \(u^2+18u+2=0\);
its conjugate gives the same field calculations.
The double root is \(\bar s=10u+13\).
The replay verifies \(C(\bar s)=0\),
\(C'(\bar s)\ne0,\ J(\bar s)\ne0,\ \bar\ell\ne0\),
and the other five roots simple and distinct from
zero and \(\bar s\).
Hensel lift this **critical polynomial** root at
the chosen place to \(s_*\), then form \(\theta_*\)
as in (1). This selects the embedding of the exact
field used in (2). In particular \(\theta_*\) and
\(\theta\) have the same residue. Put
\(\delta=\theta-\theta_*\). It has positive valuation
and is nonzero: equality would give the actual
\(W_\theta\) a repeated root, contrary to the
seven distinct proper real clocks.

The actual first five are now precisely the five simple
residue roles. Let \(U_\theta\) be their monic quintic,
and \(Q_\theta\) the monic product of the two omitted
factors. The critical factors are \(U_*,Q_*=(x-s_*)^2\).
They reduce to coprime factors, with \(U_*\) square-free.
After extending the place as needed, match each actual
simple root \(r\) to its Hensel critical lift \(r_*\).
The exact root equations give
\[
       \frac{r-r_*}{\delta}
        =-\frac{J(r)}
               {(W_{\theta_*}(r)-W_{\theta_*}(r_*))/(r-r_*)}.
\tag{3}
\]
The denominator is the polynomial divided difference
with unit residue \(W'_{\theta_*}(\bar r)\).
Thus each simple root displacement divided by \(\delta\)
is integral. The same holds coefficientwise for
\((U_\theta-U_*)/\delta\) by the monic product formula.
It holds for \((Q_\theta-Q_*)/\delta\) because it is the
difference of monic polynomial quotients in the exact
identities \(W_\theta/\ell=U_\theta Q_\theta\) and
\(W_{\theta_*}/\ell=U_*Q_*\); the division algorithm
does not invert \(\delta\) or a root separation.
In particular no estimate on the individual
displacements of the two **omitted** roots is assumed.

Subtract these product identities and divide by
\(\delta\) before reducing. If \(U_1\) is the residue
of \((U_\theta-U_*)/\delta\), this gives
\[
        U_1=(J/\ell)\,Q_*^{-1}\pmod{U_*},
                        \qquad \deg U_1\le4 .
\tag{4}
\]
The inverse is valid in residue since the two reduced
factors are coprime. This tracks the derivative of
the **moving selected quintic**, not just the
derivative of \(W_\theta\) at fixed clocks.

## 3. The normalized primitive column

Set \(P_\theta=xU_\theta\).
The actual grade-eight inclusion puts the columns
\(\mathcal JP_\theta,\mathcal J(xP_\theta)\) on the
five physical debuts in \(h\mathcal P_2(C)+\mathbb R v\)
as in the [ordinary proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md).
It follows that the actual column
\[
       Z(r)=\frac{\mathcal J((x-c_*)P_\theta)(r)
                                -k_*v(r)}{\delta}
\tag{5}
\]
also belongs to that column span, over the extended
coefficient field. We only use linear span membership,
not a new physical input or a claim that \(v\) itself
is a pure output. The remaining marked fifth
equations and scalar rank tests retain their genuine
probes.

The finite replay finds two distinct simple residue
roles at which \(\mathcal JP_*,v\) have an invertible
two-by-two minor. Thus \(c_*,k_*\) are integral at
this place, by solving (2) at the two matching
critical roots. Their residues are those computed
there; this does not presume all denominators in a
global rational-field expression are units.
The numerator in (5) vanishes at the critical root
\(r_*\) when \(P_\theta\) is replaced by \(P_*\), by (2).
Split its difference into the change of polynomial
\(P_\theta-P_*\) at fixed \(r\), and the change of its
critical polynomial between \(r_*,r\). Equations
(3)–(4) prove that every value of (5) is integral and
give its explicit residue
\[
       \overline{Z(r)}
       = \mathcal J((x-\bar c_*)\,x U_1)(\bar r)
                + \bar k_*\,v'(\bar r)
                       J(\bar r)/W'_{\theta_*}(\bar r).
\tag{6}
\]
The second term comes from the moving evaluation point:
the derivative of the critical numerator at \(r_*\)
is \(-k_*v'(r_*)\), since \(P_*(r_*)=0\).
All primitive integer denominators here are units at
19. In particular (6) is not obtained by dividing
two residue-zero scalar columns.

## 4. Fifth exclusion with the new column

Use (6) in place of the second scalar column in the
actual fifth determinants. The first scalar column
\(\mathcal JP_\theta\) and every marked or rank
condition are unaltered. The early-dead determinant
elimination, fourth monic guards, and full
no-completion / completed fifth banks now exclude
all 60 early-dead and 20 all-live roles.
The combined exact and finite tests use no sixth
or seventh output equation. This completes the
neither-selected case and with the two prior
selection cases gives the theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The standard finite-field mode uses a residue-fibre
check and the direct mode uses exact Buchberger
reductions. The pinned critical-field calculation
uses SymPy rational polynomial arithmetic.
This is a written exact local proof, not a
Lean-native or unrestricted stage bound.
