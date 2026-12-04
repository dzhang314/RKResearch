# Three cleared quadratic masks cannot fill the whole fourth pure grade

**Scoped exclusion.** In the actual real ordinary lower triangular 20-stage order-14 cell \((e_6,e_7,e_{11})=(13,14,20)\), use the [genuine three quadratic mask classes](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md): the nonzero quadratic defect \(g=Ac-c^{\odot2}/2\) is piecewise a fixed nonzero value on each mask, each mask is local at its clock, and their actual indicators span the invariant pure core \(U\) of dimension three. Assume the moving head \(w\) is identically zero on the masks, as paid whenever the weighted moving coupling is nonzero. Then \(F_4\ne U\); in particular \(f_4=4\). Both cases of three distinct mask clocks or two clocks with a split defect value are covered. No raw-mask multiplicity, diagonal sign, earlier external origin or positivity of individual output weights is assumed. This does not exclude the still-open \(f_4=4\) chronology or change the overall stage floor.

The genuine pure bands from the mask theorem are \(F_5=U+w\mathcal P_1(c),F_6=U+w\mathcal P_2(c),F_7=U+w\mathcal P_3(c)\). The original first row is one of the masks, since its defect is nonzero. The true \(F_3=g\mathcal P_1(c)\) because the grade-three rank is two and there are at least two numerical defect clocks. By the clearing assumption all actual profiles through grade seven agree within each mask (scalar clock profile and constant mask parts), and on an outside row they consist of the scalar profile and the indicated powers of \(w\). No mask row has ordinary weight.

## 1. A single aggregate mask tap and two exact chronological consequences

Assume \(F_4=U\). For any physical outside row \(i\), let \(T_
u(i)\) be the aggregate of its actual \(A\)-entries from mask class \(\nu\), zero if the class has not yet appeared. Write \(a_
u\) and \(d_
u\ne0\) for the class clock and its defect value. Since \(Ag,ACg\) lie in \(F_3,F_4\), respectively, both vanish outside. Thus
\[
                 \sum_\nu T_\nu(i)d_\nu=0,qquad
                 \sum_\nu T_\nu(i)a_\nu d_\nu=0 .
\]
The two fixed covectors are independent, so all tap rows have the form \(T(i)=\lambda_i m\) for one fixed nonzero three-entry vector \(m\). Put \(m_j=\sum_\nu m_\nu a_\nu^j\). Each genuine \(A\) of a mask indicator belongs to \(F_5\), hence its trace outside has the form \(w_i L_\nu(c_i)\) with \(\deg L_\nu\le1\). Choosing any index with \(m_\nu\ne0\) proves
\[
                           \lambda_i=w_i L(c_i)
\]
for one actual affine polynomial \(L\).

Let \(z\) be the first nonzero outside clock in physical order. There are eventually at least seven distinct ordinary weighted clocks by the positive degree-twelve scalar rule (the square of a hull of at most six labels would be a contradiction), all outside the masks, so this and the next distinct nonzero outside clock both exist. At the actual first proper exterior row, all preceding exterior clocks, if any, are zero. The genuine scalar primitives of \(x,x^2\) are exact there since \(F_2,F_3\subset U\). Subtracting \(z\) times the first equation from the second yields
\[
                  \lambda_i(m_2-z m_1)=-z^3/6\ne0 .                 \tag{1}
\]
Thus \(m_2-zm_1\ne0\) and \(L(z)\ne0\). With three distinct mask clocks all three classes have an earlier physical row, by the two null equations and Vandermonde on any two available columns. With two mask clocks, the two different-defect classes at the repeated clock are both earlier: otherwise the only nonzero possible columns have different clocks and again the two null equations force all taps zero. These arguments also cover an unavailable class of clock zero.

There is no actual outside clock-zero row before \(z\). At the earliest such exterior origin, exact scalar primitives of \(x,x^2\) give \(\lambda_i m_1=\lambda_i m_2=0\), so \(\lambda_i=0\) by (1). Its mask aggregates and its diagonal (by row sum) are zero. All preceding actual stage inputs through grade six are constant on each mask and hence killed at that row; consequently its true nontrivial stage weights through grade seven all vanish. At clock zero the pure profiles through seven are therefore zero, contrary to \(L_7(0)\ne0\).

There is also no exterior origin between \(z\) and the next distinct proper exterior clock. First, at every preceding exterior row still at clock \(z\), the same subtraction of the true \(x,x^2\) equations gives (1); every earlier exterior column of that row is at \(z\), and cancels in the subtraction. Therefore \(\lambda_i\) and then \(w_i=\lambda_i/L(z)\) are constant across those exterior rows. Now at the supposed first intervening exterior origin, write \(t\) for its aggregate taps from the preceding exterior rows at \(z\). Exactness gives \(\lambda_i m_1+tz=0\), \(\lambda_i m_2+tz^2=0\); by (1) both aggregates vanish. The diagonal is again zero by row sum. In addition to the maskwise constancy, all the preceding exterior profiles at \(z\) are identical through grade seven because their clocks and head values agree. This row therefore also kills all actual preceding inputs through grade six and contradicts \(L_7(0)\ne0\). This excludes every possible exterior origin interposed before the second proper witness, not merely the first raw one.

## 2. Distinct mask clocks: the exact second-pivot determinant

Let \(P\in\mathcal P_2\) interpolate the three defect values \(P(a_\nu)=d_\nu\). The genuine grade-two contrast \(Z=P(c)-g\) vanishes on every mask. At the first proper exterior row \(z\) it has zero inputs strictly before it. If its pivot value is nonzero, the true \(CA-AC-A^2\) applied at grade two lies in \(F_4=U\) and is zero there, forcing a zero diagonal. If the pivot value is zero, the next two reads need no diagonal refund. In either event both \(A Z\) and \(A(CZ)\) give zero there. Their pure errors are in \(F_3,F_4\), both zero outside, so
\[
                         JP(z)=J[xP](z)=0 .
\]
This forces \(P(x)=\kappa z^2 P_0(x/z),\ \kappa\ne0\), with \(P_0(t)=t^2-t+1/6\), the degree-two ordinary orthogonal polynomial under this scaling.

All three mask classes debut before \(z\) by §1, and there is no earlier exterior origin. At each debut \(AZ=0\) by actual prefix zeros. The actual \(AZ\) has scalar profile \(JP\) and pure discrepancy in \(F_3=g\mathcal P_1\), so it is constant within each mask. It follows that \(AZ\) vanishes on **every** mask row, including later members of those classes. At exterior rows it is exactly \(JP(c)\) because \(F_3\) vanishes there.

Let \(y\ne0,z\) be the next distinct proper exterior clock. The two genuine grade-three inputs \(AZ\) and \((C-z)Z\) both vanish on every row strictly before that pivot: on masks by the just-paid identity, and on earlier exterior rows at \(z\) by the first primitive identity and the clock factor. No intervening exterior origin occurs by §1. At \(y\) their actual primitives are exact outside since \(F_4=U\). Thus the **same** literal diagonal must satisfy
\[
      a_{ii}JP(y)=J^2 P(y),qquad
      a_{ii}(y-z)P(y)=J[(x-z)P](y).
\]
Eliminate the diagonal without dividing by either input. With \(t=y/z\), the determinant is \(\kappa^2 z^7\) times
\[
               J^2P_0(t)(t-1)P_0(t)-J[(x-1)P_0](t)JP_0(t)
                           =t^2(t-1)^4/72 .
\]
This is nonzero at the actual second proper distinct clock. Contradiction.

## 3. Split clock: the first-pivot contradiction

Now there are two mask clocks, \(a\) hosting the two distinct defect values and \(b\ne a\) hosting the other. Both split classes precede the first exterior proper clock \(z\), and no exterior origin precedes it. The repeated clock \(a\ne0\): if \(a=0\), the two null equations in §1 force the third tap zero and therefore all aggregate mask contributions to \(x,x^2\) are zero, contradicting (1).

Use \(P=(x-a)(x-b)\) as an actual scalar grade-two input. It vanishes on every mask. The first proper exterior pivot argument of §2 applies verbatim: if needed the genuine grade-four commutator refunds the diagonal, hence \(JP(z)=J[xP](z)=0\). Thus the monic \(P\) is \(x^2-zx+z^2/6\). But at both earlier split-mask debuts, the true \(AP(c)\) is zero by the whole-prefix vanishings. Its scalar profile there is \(JP(a)\) and its pure part in \(F_3=g\mathcal P_1\) is each respective defect value times the same affine value at \(a\). Since the defect values are distinct,
\[
              JP(a)=0,\qquad JP(a)=a^2(3b-a)/6 .
\]
So \(a=3b\ne0\). The monic Legendre form would require \(z=a+b=4b\) and \(ab=z^2/6\), inconsistent with \(ab=3b^2\). This excludes the split-clock case as well.

## Replay

The two exact paths verify the normalized second-pivot determinant and split-clock polynomial. The actual pure identities, signs, and genuine chronological zeros above are the argument. The general real interval remains \(20\) to \(21\); no whole-tableau Lean result is claimed.
