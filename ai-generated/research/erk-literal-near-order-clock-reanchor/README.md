# A literal late pair can be re-anchored at an earlier same-clock row

**Reusable result.** Let \(A,b\) be a real strict explicit
Runge–Kutta tableau of rooted order at least \(n+1\),
using grade equal to rooted tree size minus one and \(n\ge3\).
Suppose the actual stages \(k<\ell\) have equal Butcher
weight vector reads for every tree through grade \(n-2\).
Let \(j<\ell\) be another actual stage at their common
clock, allowing \(j=k\). A single invertible lower triangular
row change replaces the grade-through-\((n-2)\) duplicate
at \(\ell\) by a duplicate of \(j\). It preserves all genuine
scalar elementary weights through grade \(n\), all physical
clock coordinates and physical positions, and all numerical
Butcher weight vector reads through grade \(n\) at rows
other than \(\ell\). It need not preserve individual ordinary
weights, the new \(\ell\) read at higher grades, or later
incoming taps. No stage is removed and it is not a general
row operation on arbitrary larger grade products.

For a nonzero real \(\alpha\), let \(S\) be the identity
except for its actual row \(\ell\), which is
\[
        e_j^{\mathsf T}+\alpha(e_\ell^{\mathsf T}-e_k^{\mathsf T}).
\]
Set \(A'=SAS^{-1}\), \(b'=bS^{-1}\), using \(b\) as a row.
The matrix \(S\) is lower triangular and invertible
because its \(\ell,\ell\) entry is \(\alpha\). As the three
indices have the same clock, \(S\mathbf1=\mathbf1\)
and \(S C=C S\) for \(C=\operatorname{diag}(c)\).
Consequently \(A'\) is strict and \(A'\mathbf1=c\).
In fact every incoming row strictly before \(\ell\) is
unchanged: \(S\) is the identity there, and that incoming
row has no entry at \(\ell\), the only changed row
of \(S^{-1}\). Rows after \(\ell\) can change their taps.

## 1. Exact product transport, not arbitrary interpolation

Use \(\Phi(t)\) for the genuine Butcher weight vector
of a tree \(t\), with product from rooted sum \(t\#u\)
and unary extension \([t]\). Its scalar elementary weight
is \(b\Phi(t)\). In the new tableau, induction gives
\[
                     \Phi'(t)=S\Phi(t),\qquad \operatorname{grade}(t)\le n .
\]
The initial constant is unchanged. Unary extension
uses \(A'S=SA\). For a root product let \(f,g\) be the
two genuine input profiles of grades \(r,s\) with
\(r+s\le n\). At all rows other than \(\ell\) the
identity \(S(f\odot g)=(Sf)\odot(Sg)\) is immediate.
At row \(\ell\) there are exactly the following
grade alternatives.

* If \(r,s\le n-2\), each input has equal reads
  at \(k,\ell\). The old product has equal reads
  there too. Thus \(S\) reads \(f_j,g_j\), or
  \(f_jg_j\), respectively, establishing the product.
* Otherwise one input has grade \(n-1\) or \(n\), so
  the other has grade at most one. Every grade-at-most-one
  genuine input has the same read at \(j,k,\ell\) since
  the constant and clock agree there. Factoring this
  common read out of the \(\ell\) functional gives the
  same transported product. This explicitly covers
  a grade-ten profile against the grade-one clock
  when \(n=11\); no equality through grade ten of
  the original pair was required.

These splits cover all genuine rooted sums (or repeated
binary grouping of a larger root product).
Because \(b'S=b\), every scalar elementary weight
through grade \(n\) is unchanged. All true numerical
and pure flags through that grade transport by \(S\):
the scalar models of the formal tree inputs have not
changed. Ordinary alignment \(bA=b(I-C)\), if present,
transports by commutation with \(C\); the genuine
\(b(I-C)^mA-b(I-C)^{m+1}/(m+1)\) rows and their
right \(A,I-C\) marks transport by \(S^{-1}\).
None of these claims says that a previously nonzero
individual coefficient \(b_i\) retains its value.

## 2. Application to the fixed literal ERK12 chart

Independently of any proof using the untouched original
coordinates, consider the
[literal fixed pooling chart](../erk12-nineteen-uncoupled-literal-fixed-merge/README.md)
with one-clock \(h=h_{18}(e_{18}^{\mathsf T}-e_k^{\mathsf T})\),
\(h_{18}=-b_{18}(1-\kappa)^2\ne0\), and canonical
honest fixed \(\kappa\) representative \(j=i_\kappa<18\).
This allows both the honest literal pair (\(j=k\))
and the dirty opposite pair with a separate honest
\(j\). The pair agrees through true \(E_9\) since
\(h\) is the paid grade-two row. Take \(n=11\),
\(\ell=18\), and \(\alpha=b_{18}/\omega_\kappa\),
where \(\omega_\kappa>0\) is the actual pooled
Lobatto weight. This real \(\alpha\) is nonzero.
The *actual* original row at the numerical \(\kappa\)
fibre has the exact form
\[
          b^{[\kappa]}=\omega_\kappa e_j^{\mathsf T}
                       +b_{18}(e_{18}^{\mathsf T}-e_k^{\mathsf T}).
\]
It follows from row 18 of \(S\) that
\(b'^{[\kappa]}=\omega_\kappa e_{18}^{\mathsf T}\).
Other clock pools and other individual weights are
unchanged. The new physical18 is honest (in fact
equal to \(j\) on true inputs through grade nine),
so the transformed tableau has precisely seven honest
positive scores and twelve zero output weights.
Its alignment and protection still hold. Also
\[
 h'=hS^{-1}=-\omega_\kappa(1-\kappa)^2
                         (e_{18}^{\mathsf T}-e_j^{\mathsf T}).
\]
Thus the corrected ordinary row still puts the entire
canonical weight at \(j\), at the same physical position,
though the original individual weight at \(j\) is now
zero. No comparable normalization is asserted when
the literal pair's clock has no honest antecedent.

The core directions and heads can be taken as
their actual transforms by \(S\) on columns
and \(S^{-1}\) on rows. In particular for the
primal and dual heads \(w,s\), \(w'=Sw,\ s'=sS^{-1}\).
Every literal clock projector \(\Pi_a\) commutes
with \(S\), so the exact pooled Cauchy coefficients
satisfy
\[
          s'\Pi_a\mathbf1=s\Pi_a\mathbf1,\qquad
          s'\Pi_a w'=s\Pi_a w
\]
at each true clock. The actual square, marker, and
their scalar polynomial coefficients can therefore
be kept as in the original lift by transporting
the true flags, and the active hull \(B_9\) and
square residue stay unchanged. The literal first-five
rows and all their reads are unchanged. Physical18
and the terminal incoming coefficients may change;
an original chronology claim that depends on the
*uncompensated* weight at an earlier rough or honest
\(\kappa\) row is not preserved by this operation.

The application is an optional exact normalization.
Neither the literal pooling/chronology result nor the
complementary-clock tap proof needs this shear. This
is a written general rooted induction and contains no
new scalar or native lower-bound claim.
