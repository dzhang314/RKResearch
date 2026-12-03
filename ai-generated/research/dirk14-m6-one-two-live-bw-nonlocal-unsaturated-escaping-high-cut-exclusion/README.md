# Real DIRK14 M6 (1,2): the two high exterior counts fail with a genuine unsaturated fourth head

**Exact scope.** Assume an original real ordinary width-19
order-14 lower triangular RK tableau, full \(E_{11}\), actual
double gain \(E_7\to E_8\), core ranks \((k,z)=(1,2)\),
live numerical \(q,bw\) pools, an actual nonlocal cubic
\(d\notin U_r\), and \(f_5=3\) with \(F_4\not\subset U_f\).
With the **actual exterior assignment** of the
[clean two-cut proof](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-clean-two-cut/README.md),
\(j=\deg\Omega\) cannot be six or seven. That proof
leaves \(j=3,4,5\), which are not excluded here.
In particular a possible exterior head at a zero of \(R\)
is not discarded, regardless of the physical position
of its copies. We do not use the missing grade-five
forward core direction or assert a new real stage bound.

## 1. A genuine eighth-grade complement from only two local readings

Use the [original M6 spine](../dirk14-m6-original-low-core-exits/README.md)
and the preceding two-cut proof. The remaining reverse-core
clock \(\theta\) is proper, headed and genuinely nonclass,
with \(U_r=\mathbb R\ell\) supported there. Keep \(X=w+u_X\)
the actual grade-four head, \(bX=dR\) with nonzero affine-or-
constant \(R\), and \(bU_f\subset U_r\). On the local vectors
\(1_\theta,X|_\theta\) the determinant of the covectors
\(b,d\) is
\[
 \mu_b(\theta)\mu_{dX}(\theta)
          -\mu_{bX}(\theta)\mu_d(\theta)
                    =\beta_\theta W(\theta)\mu_d(\theta)\ne0 .
\]
This uses \(\mu_b=\beta_\theta+R\mu_d/W\),
\(\mu_{bX}=R\mu_d,\ \mu_{dX}=W\mu_d\);
every factor is earned by the genuine square/support proof.
Neither the number of ordinary-live raws nor a pointwise
identity \(bU_f=0\) is used.

Choose a literal row \(r\) at \(\theta\) with \(\ell_r\ne0\).
Subtract from \(e_r\) the unique linear combination of
\(1_\theta,X|_\theta\) with the same actual \(b,d\) readings.
Call the resulting physical vector \(L\). It has support
only at \(\theta\), \(b(L)=d(L)=0\) and
\(\ell(L)=\ell_r\ne0\), since the two local traces
are killed by \(\ell\). It belongs to the **actual**
\(E_8=\operatorname{Ann}(dP_2)\) by single-clock support
and the genuine \(M_5=dP_2\) flag. It is not in the
numerical \(B_8=P_7(c)+U_f+wP_4\), which has dimension
fifteen and lies in \(\operatorname{Ann}\ell\).
The actual \(E_8\) has dimension sixteen, so this gives
\(E_8=B_8\oplus\mathbb R L\).
There is no claim that \(L\in F_8\), or that any product
detects it at an earlier grade.

## 2. The actual commutator pays four signed high samples

Retain the literal clean row \(i\) at fixed proper \(\sigma\),
the true grade-six input \(R_6\) with scalar \(xP\) supported
only at \(i\) and the terminal, and its nonzero actual
diagonal \(\delta_i\). The true
\(Z=(CA-AC-A^2)R_6\in F_8\) is zero before \(i\) and has
value \(-\delta_i^2\sigma P(\sigma)\ne0\) at \(i\):
there \(R_6\) is first supported, and the scalar model
of the commutator is zero by \(xI-Ix-I^2=0\).
Use the actual decomposition of \(E_8\) to write
\[
               Z=p(c)+u+wQ_4(c)+\gamma L,
  \qquad p\in P_7,\quad u\in U_f,\quad Q_4\in P_4 .
\]
For every \(q_5\in P_5\), \(b(Zq_5(c))=0\) by the
\(8+5=13\) ordinary pure test. The \(u\) term contributes
zero since \(bu\in U_r\) and every local scalar unit
is killed by \(U_r\); the \(L\) term contributes zero
by its one-clock support and \(b(L)=0\). For the
head term use the original \(bw=dR-bu_X\), not a
pointwise simplification: the \(bu_X\) term also
kills all scalar functions, and \(d(RQ_4q_5)=0\)
by degree at most ten. The scalar exactness then gives
\(\int_0^1 p(x)q_5(x)\,dx=0\) for every \(q_5\in P_5\).

The actual origin row has \(Z=0\), \(U_f=w=0\) there
(the row is the literal zero first row and these are
actual pure stages), and \(L=0\) since \(\theta\) is
proper. Thus \(p(0)=0\). At the literal clean \(i\)
the other terms vanish by the clean selector and
\(\theta\ne\sigma\), so \(p(\sigma)\ne0\).
Hence \(p\) is a nonzero multiple of
\(H_8=L_6+L_7\), the shifted Legendre combination
anchored at zero. Normalize this multiple to one.

At each earlier assigned exterior label \(t\in\Omega^{-1}(0)\),
**all** its actual \(d\)-live raws are strictly before \(i\).
The localized \(d\)-pairing of \(Z\) is therefore zero.
The \(u\)-term pairs to zero by its genuine grade-six
localization, the \(L\)-term is absent off \(\theta\), and
\(\mu_{dw}=W\mu_d\). Since \(\mu_d(t)\ne0\), this gives
\(H_8(t)+W(t)Q_4(t)=0\). It uses no requirement that
these \(d\)-live raws have identical head amplitudes,
in particular if \(R(t)=0\).
Thus \(\Omega\mid H_8+WQ_4\). Its quotient has degree
at most \(8-j\) and at each of the four roots of \(f\)
has value
\[
                         A_*(t)H_8(t)/T(t).
\]
Indeed \(W(t)=0,\ T(t)\ne0\), and
\(\Omega(t)A_*(t)=T(t)\) from the genuine first cut.

## 3. Exact fixed high obstruction

The clean two-cut theorem gives
\(A_* B_*=\mathrm{const}\,\mathcal F_\sigma\)
with \(\deg A_*=7-j\), where \(\mathcal F_\sigma\)
is the fixed nonzero quartic on the five other
proper sites with values \(-\beta_t P'(t)T(t)
\int_t^1(1-x)P(x)\,dx\), up to overall nonzero scaling.

For \(j=7\), \(A_*\) is a nonzero constant, so the
four values \(H_8(t)/T(t)\) on the \(f\)-roots must
fit degree at most one. The degree-two and degree-three
coefficients of their degree-three interpolant are
not both zero.

For \(j=6\), \(A_*\) is affine with a finite root \(\xi\)
of \(\mathcal F_\sigma\). Let \(G_0,G_1\) be the cubic
coefficients of the four-point interpolants of
\(H_8(t)/T(t)\) and \(tH_8(t)/T(t)\), respectively.
The actual quotient's degree at most two would give
\(G_1-\xi G_0=0\). But the homogeneous value
\(\mathcal F_\sigma^{\rm hom}(G_1,G_0)\ne0\).
This covers a zero \(G_0\) as well, without dividing
at such a specialization. These are the two high
tests of the [published fixed cofactor driver](../dirk14-m6-one-one-nonlocal-constant-live-complete/README.md),
using only its fixed scalar result.

The standalone replay computes both tests at all
30 ordered pairs of distinct fixed proper roots at
four complete split primes. Both backends also check
the simple root, leading, sign-independent primitive
and cardinal denominator guards. The normalizations
and all tested data are in the fixed algebraic root
field: \(429\), all primitive denominators and all
pairwise root differences are units at these places.
Since the fixed six roots are integral and have all
six distinct reductions, every characteristic-zero
assignment is included at any prime above a checked
place. A vanishing homogeneous value or both zero
affine coefficients there would contradict the exact
residues. No unknown abscissa (including \(\xi\)),
tableau tap or diagonal is reduced.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The fixed standard backend uses coefficient multiplication
and finite-field Lagrange formulae; the direct one uses
signed elementary-symmetric coefficients, rational
primitives, and independent Vandermonde solves.
No FLINT or Lean is required by this packet's own replay.
