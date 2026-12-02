# Real DIRK14 M6 (1,2): direct first-support interpolation at the second through fourth ordinary cuts

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 physical stages, full \(E_{11}\), actual M6 gain \(E_7\to E_8\),
\((k,z)=(1,2)\), zero numerical \(bw\) pools and actual \(F_4=U_f\).
Assume both-proper \(h=e=2\), actual \(\theta\) distinct from
the shared clocks \(a,b\), and both their actual shared heads
mismatched. Use the
[both-mismatch physical chronology](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-both-mismatch-cut/README.md):
both actual shared heads precede even the first weighted proper
forward cut. Let \(i_m\), \(2\le m\le4\), be the \(m\)-th such
cut, ordered in forward chronology by the inverse weighted
proper debuts with the same permitted degree-six scalar test
weights. Its proper fixed clock is \(s\). The proper tested
weights here are the original ones; \(i_m\) is the latest
physical ordinary-live raw at clock \(s\).

Assume all original ordinary-live numeric-zero raws and all
original ordinary-live off-grid raws are physically earlier
than \(i_m\). When \(\theta\) is proper fixed and is **not**
a preceding proper cut label, assume its unit on the strict
physical prefix before \(i_m\) is matched by the genuine
local \(U_f|_\theta\). No such extra unit premise is needed
off the proper fixed grid, or at a prior erased proper label.
If at least one exterior head retains a later signed detector
at \(i_m\) in §1, then its actual ordinary clean diagonal is
zero. The statement holds independently for each \(m=2,3,4\),
regardless of the placements of the two shared ordinary clean
rows. This is a literal chronology lemma, not a width bound.

## 1. Genuine local ratios on the strict physical prefix

Use \(f=G/J=xR_4\) monic, \(u=S/J\) with the same scale,
\(R_4\) monic on the other four proper fixed roots, and
\(\gcd(f,u)=1\), \(0\ne u\in P_1\).
For each exterior head outside \(\theta\), its unique
ordinary-zero head raw is assigned earlier or later by its
physical position relative to \(i_m\). At a headed
\(\theta\), include it on the later side only if its later
nonterminal restriction of \(d\) is not a scalar multiple
of the later restriction of \(\ell\); otherwise assign
it earlier. These are the same true local conditions as
in the parent; this use needs only the original trace,
not any particular reverse p-polynomial comparison.

At each earlier exterior the effective head-to-unit ratio
is \(W_t=-f(t)/u(t)\). At an earlier-assigned \(\theta\)
the actual \(d_\theta-c\ell\) is supported on earlier raws,
has nonzero unit read and the displayed ratio by the
localized terminal identity. The nonterminal annihilator
of the true local \(U_f\) on that block is
\(\operatorname{span}(d_\theta,\ell)\); the actual pool
of \(d\) is nonzero there. Consequently when \(\theta\)
is assigned later, *any* earlier supported functional
killing \(U_f\) is an \(\ell\)-multiple and kills both
unit and head. This pays earlier matching without inventing
a head at a later row. At numeric one keep the literal
terminal separate; \(d,\ell\) vanish there.

At the two earlier actual shared head raws let their signed
amplitudes be \(W_a,W_b\ne0\). For \(t=a,b\) put
\[
        \kappa_t=-W_t u(t)/t-R_4(t).
\]
These are nonzero, since
\(\kappa_t=-(W_t/t)(u(t)+f(t)/W_t)\) and both actual
fits are mismatched. No division by \(u\) at a shared
clock occurs.

Let \(r\ge1\) be the number of exterior heads on the later
side; there are \(6-r\) earlier exterior labels. Let \(M\)
be the monic product of the factors of all earlier exterior
labels and the \(m-1\) prior proper cut labels. These are
pairwise distinct, since exterior heads are not proper fixed
labels. Thus \(\deg M=m+5-r\le m+4\), and \(M(s)\ne0\).

## 2. Interpolating a paid two-share correction with no lost pole

Seek \(Q\in P_m,H\in P_{m+3}\) with
\[
                         uH=R_4 Q+M.                  \tag{1}
\]
Prescribe the two shared values
\(Q(t)=M(t)/\kappa_t\) for \(t=a,b\). This prescribes zero
at any preceding shared clean cut. The remaining condition
on \(Q\) is just one of the following.

* If \(u\) is a nonzero constant, prescribe the coefficient
  \([x^m]Q=-[x^{m+4}]M\). Then the monic \(R_4\) makes the
  right side of (1) have degree at most \(m+3\). The two
  distinct shared values can be assigned independently
  after this leading term, since \(m\ge2\).
* If \(u\) is affine with root \(\zeta\) different from
  \(a,b\), prescribe \(Q(\zeta)=-M(\zeta)/R_4(\zeta)\).
  The denominator is nonzero by coprimality. The three
  distinct values are attainable in degree two, so the
  right side divides by \(u\) exactly, producing
  \(H\in P_{m+3}\).
* If its affine root is a shared \(t\), the prescribed
  \(Q(t)=M(t)/\kappa_t\) already makes the numerator in
  (1) zero there: \(\kappa_t=-R_4(t)\ne0\).
  Prescribe in addition its derivative by
  \[
     R_4(t)Q'(t)+R_4'(t)Q(t)+M'(t)
                     =-u'(t) W_t Q(t)/t .
  \]
  This is possible by the nonzero \(R_4(t)\) and \(t\),
  and a quadratic interpolation with the two distinct
  shared values and one derivative. Ordinary exact
  division then gives \(H\in P_{m+3}\) and
  \(H(t)=-W_t Q(t)/t\) at the shared affine pole.
  This also works when \(Q(t)=M(t)=0\) at a prior clean,
  in which case the numerator is forced to have the
  appropriate double root.

Set \(p=xH\in P_{m+4}\). On any earlier exterior, (1)
and \(M(t)=0\) give \(p(t)+W_tQ(t)=0\) by its actual
nonzero \(u(t)\). At a shared head with \(u(t)\ne0\),
(1) and the prescribed \(Q(t)\) give the same exact
matching for the actual mismatched \(W_t\); at a shared
pole the derivative just paid it without division.
At a prior unshared proper label, \(R_4(t)=M(t)=0\)
and \(u(t)\ne0\), so \(p(t)=0\), and no head is there.
Prior shared clean labels have \(p=Q=0\) as well.
The literal origin is anchored by \(p(0)=0\).

These actual matches and the scope unit premise at a
proper \(\theta\) allow \(g\in U_f\) to make
\(Z=p(c)+wQ(c)+g\) vanish on the **entire strict
physical prefix before \(i_m\)**. Off \(\theta\) only
true local masks remain; the actual earlier headed
\(\theta\) was handled in §1. At a nongrid unheaded
\(\theta\), or on the nonterminal subblock of unheaded
numeric one, the earlier unit is in \(U_f\) by the
literal terminal identity; at zero both pure low
profiles vanish. All corrections are by the actual
clock-invariant \(F_4\), with no row identification.
The actual grade is \(m+4\): the scalar star powers
give \(p(c)\), and \(wP_m\subset F_{m+4}\) is the true
\(F_6,F_7\) band for \(m=2,3\) and follows by actual
\(C F_7\) for \(m=4\). A direct sum at grade eight is
not assumed.

The scalar \(p(s)\) is nonzero. If shared, the genuine
value \(Q(s)=M(s)/\kappa_s\ne0\) gives
\(p(s)=-W_sQ(s)\ne0\), even at the affine pole. If
unshared, \(R_4(s)=0\) and \(u(s)\ne0\) give
\(p(s)=sM(s)/u(s)\ne0\).
At the actual \(b\)-live raw \(i_m\) its pure \(w,U_f\)
values are zero: a shared \(b\)-live raw is outside
\(\theta\); an unshared proper block is unheaded, and
\(bU_f=0\) literally. Thus \(Z_{i_m}=p(s)\ne0\).

## 3. Original ordinary trace kills the literal first-support commutator

The actual \(Y=(CA-AC-A^2)Z\) is pure \(F_{m+6}\) by the
scalar anchored integration identity and genuine grade cost
two. It is zero strictly before the pivot on the original
triangle. Its actual pooled ordinary reads
\(B_t=\sum_{c_i=t} b_i Y_i\) satisfy moments against each
\(x^j,\ 0\le j\le7-m\), by total grade at most thirteen.
The stipulated physical ordinary support removes all off-grid
terms and the zero-clock term from these reads. At the
\(m-1\) prior proper clocks every original ordinary-live
raw is at or before its own inverse-debut representative,
hence before \(i_m\) as well. Therefore at most \(8-m\)
distinct fixed grid sites can have nonzero \(B_t\).
The \(8-m\) paid moments yield \(B_t=0\) by Vandermonde
rank. At the actual pivot its original \(b\) is nonzero,
all earlier contributions vanish and there is no later
ordinary-live raw at its clock. Thus \(Y_{i_m}=0\).
Its literal first-support value is
\(-A_{i_mi_m}^2 p(s)\), so the actual diagonal is zero,
as claimed. No positivity of signed individual weights
or identity of numerical \(E_8\) and true \(E_8\) is used.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify and rerun the exact original chronology
parent. The new local interpolation and rank arguments use
no finite specialization or native compiler.
