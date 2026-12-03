# Genuine \(E_2\) and \(H_1\) zeros on the literal old-\(u\)/raw-\(a\) contact

This is a **scoped real continuation**, not an order-eleven
tableau or a global stage bound. In the
[literal-contact rough-\(w\) method](../erk12-f15-rough-w-first-old-contact-nineteen-ten),
both originally unpaid \(E_2,H_1\) now vanish at the same
regular point. The original exact nodal and affine safe gates,
three early equations, actual distinct rows at the shared
clock, and original physical guard checks remain intact.
The distinct higher \(H_*,d_3\) gates are still unpaid.

## 1. The old-u/raw-a split is not a hidden steering parameter

Here \(a=u\), \(K_9(a)=0\), and \(Q=\rho_bK_9(b)\ne0\).
The pooled rule on eleven labels is independent of the
choice of split mass \(\lambda_a\). In the exact safe-affine
formula, \(m,r_0,r_1\) each scale with \(\lambda_a\);
hence the true release \(d\) is unchanged. Thus the actual
\(\rho_a\) and earlier raw-weighted taps in column \(a\)
scale with \(\lambda_a\), whereas
\(v_a=Q/[\rho_a(a-b)]\) scales with \(1/\lambda_a\).
The real six low pure moments, the actual \(\mathcal B\)
operator and \(E_2\) are unchanged. The normalized
\(H_1,H_*\) scale with \(1/\lambda_a\), and \(\delta\)
with \(\lambda_a\); their genuine physical tests are
unchanged. In particular a nonzero derivative of bare
\(H_1\) with respect to this split alone does not steer
an actual root.

This is also a literal physical shear of the distinct
rows: the first raw \(a\) differs from its old mate by
the actual \(V_a\) actuator only, since \(\operatorname{ev}_aD\)
is that old unit coordinate. The later raw entries in
column \(a\) scale inversely to its raw-row difference,
with the complementary old contribution placed in the
old \(u\) column. Thus this is a triangular similarity
and the corresponding output-weight shear, keeping the
clock vector fixed. The two coordinates already agree
through size six; for sizes at most twelve at most one
child can have size at least six, so the affine shear
commutes with the product of actual child factors.
A rooted induction proves preservation of all elementary
weights in these grades, not similarity invariance for
arbitrary rooted products.

The separately checked contact Jacobian uses the *original
eleven-label geometry*, not a limit derivative from
the off-old point. At the earlier contact anchor, the
projected \(E_2,H_1\) derivatives on the three low equations
and actual affine/node conditions have an invertible
physical \((e,w)\) minor, about \(+3.15168\cdot10^{-6}\).
This report distinguishes the real steering from the
mass split above.

## 2. Exact five-equation root

The certified center uses the physical variables
\((\rho,u,x,w,y)\), with \(a=u\). At each evaluation,
\(z\) is the own eleven-label nodal ratio and \(d\)
the own exact affine safe release, with all original
cardinal denominators nonzero. The five equations
are the three original low primitive equations and
the two uneliminated original \(E_2,H_1\) after the
actual six high taps have been solved on the same
\(z/w\) and \(h\) feature systems. No previously
published off-contact source ranks or derivatives
are used in this solve.

An exact rational preconditioner and outward AD
on a maximum-norm box of radius \(10^{-101}\) give
center move \(<10^{-139}\) and contraction bound
\(<10^{-58}\). Hence the five original equations
vanish exactly at a real point. The original
eleven scalar labels have gap \(>.0139\) and the
checked original coordinate, causal, and feature
pivots are all \(>5\cdot10^{-11}\) in absolute value.
Here the actual \(z\) is near \(.73812630\) and
the actual normalized feed release near \(-.29741355\).
The actual old-u and raw-a rows remain separate
and strict.

The two original marked identities used to check
this result are the same algebraic formulas but
with actual \(K_9(a)=0\) and the contact-derived
scalar offsets. For a size-seven child with
degree-eight coefficient \(p_8\), its true unary
earlier pair is \(V^{a,b}(q_t)+p_8R\), now with
\(R_a=0\), and the original d2 discrepancy is
\(p_8 E_2\) on the mixed chain. On a safe size-seven
input, the double-unary \(w\) difference is
\(\delta H_1\) times the true \(r_1\) coefficient.
The actual safe bush has unit \(r_1\) coefficient.
These are original rooted comparisons, not an
inferred rank count from matching clocks.

## 3. Original recursive checks and remaining failures

Both independent literal recursions verify all 200
original \(d_2\) comparisons on inputs through size
eight, and that the actual safe bush-seven
double-unary \(H_1\) comparison vanishes. They
retain the twenty actual separated old-u/raw-a
size-seven profiles. The previous safe bush-eight
unary at \(w\) is still quiet at its original grade.
By the exact marked-root induction of the
contact architecture, the 1,205 ordinary
conditions through ten hold exactly; both
literal sweeps independently verify them.

The unchanged separate residuals are
\[
  H_* \simeq -5.46256964451977\cdot10^{-6},\qquad
  d_3\text{ scalar gate}\simeq+2.70434890976739\cdot10^{-8}.
\]
At the actual elementary weights these give twenty
nonzero remaining mixed \(d_1\) tests
(first \(+3.52625521722649\cdot10^{-10}\)) and twenty
nonzero \(d_3\) tests
(first \(-1.68648541361057\cdot10^{-8}\)).
A separate full size-eleven sweep again fails,
with genuine chain defect
\(-2.45818350096163\cdot10^{-9}\).
The two paid comparisons do not stand in for the
missing ones.

## Replay

Python 3 and python-flint. For out-of-tree runs
set RK_RESEARCH_DIR to the canonical
ai-generated/research with the pinned prior
contact packet.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B direction.py | cmp - direction.log
    python3 -B exact_eh.py | cmp - exact_eh.log
    python3 -B words.py | cmp - words.log
