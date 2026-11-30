# Real DIRK14 M5 zero pools: invariant disjoint fourth fails on the fixed early head prefix

**Scope.** In the original width-19 real ordinary order-14
DIRK full-\(E_{11}\) \(M_5\) gain, take
\((k,z)=(2,2)\), every numerical \(q\)-pool zero,
and the true invariant fourth
\(f_4=2,\ F_4=U_f,\ f_5=4\).
Assume its two actual literal local indicator masks
span \(U_f\), and \(w\) is pointwise disjoint from
both masks. This case is impossible.
The proof uses only the degree-seven forward
linear bank. It does not assume anything about
which true reverse fourth or about \(E_9=D_\infty\).
Mask/head overlap or any nonzero-pool case is
not addressed in this separate result.

## 1. The old linear lemma has exactly the true paid grades here

By the
[original zero-pool seven-head strip](../dirk14-m5-two-two-zero-pool-unsaturated-exclusion/README.md)
before its unsaturated specialization,
\(e_s=G(c)+u_s\) with \(u_s\in U_f\) and \(G=xD\).
At every unmasked nonterminal physical row the
clock is a root of \(G\); at the literal terminal
it is 1. In particular no unmasked preterminal
numeric-1 or off-grid value occurs. The seven actual
head labels, now all unmasked, are exactly the
seven roots of \(G\) (the literal terminal has \(w=0\)).
The true ordinary numerical Lobatto masses are all
positive; neither mask contributes its clock pool,
by \(bH\in U_r\). Thus each of the six proper
grid labels occurs in the complement of the masks.
No sign on an individual physical weight is used.

Consider the principal forward matrix \(T\) on
the literal complement of the two mask indicators.
A scalar input \(p(c)\) is cleared on those masks
by subtracting its two numeric mask values by true
\(F_4\) indicators. Its grade is at most
\(\max(4,\deg p)\). For an anchored polynomial of
degree at most six the actual one-step value on the
complement is
\[
           T(p)=Jp+wR_p,\qquad
 \deg R_p\le
 \begin{cases}1&\deg p\le4,\\2&\deg p=5,\\3&\deg p=6.\end{cases}
\]
Here the grade-five, six and seven pure bands are
genuinely \(U_f+wP_1,U_f+wP_2,U_f+wP_3\).
Because \(w\) is pointwise unmasked,
it and \(Cw\) are true \(F_5\) inputs, and \(C^2w\)
is true \(F_6\). Hence the three actually headed
reads \(T(w),T(xw),T(x^2w)\) have multipliers
of degrees at most \(2,2,3\) respectively.
All are through \(E_7\).

For completeness the literal commutator in \(T\)
has the same low-degree bounds as the full
forward commutator modulo the mask correction:
first applying \(A\) to a masked-cleared input
and clearing its two mask coordinates again
subtracts a genuine \(F_4\) vector, whose further
advance is in \(F_5\). Multiplying by the clock
commutes with clearing. Thus an anchored input
of degree at most four has commutator error
\(wP_2\) on the complement; an anchored scalar
through degree five, or that plus \(w\) times an
affine polynomial, has commutator error \(wP_3\).
The scalar primitive commutator is zero by
\(xJ-Jx=J^2\). This also pays the first-pivot
diagonal refund, whose true entry is minus
the diagonal square times that first nonzero
input. None of these assertions use grade nine.

These are exactly the linear hypotheses of §§2–5
of the
[invariant five-head lemma](../dirk14-m4-invariant-fourth-five-head/README.md),
not its \(M_4\)-specific mask-product inference in
§1. The first raw origin is unmasked and has
\(x=w=0\). Remove dormant zero states, fold only
identical nonzero \((x,w)\) states into their
first representatives, and merge active zero
states after the permitted diagonal similarity
on each such coordinate. All these operations
preserve the tested first and second steps:
anchored scalar inputs are zero at active
zero, and every tested headed or error output
there scales with \(w\). At nonzero clocks all
tested first-step values agree at copies of
\((x,w)\), so no later source is introduced.
The old lemma uses at least five distinct
nonzero numerical labels; here six proper labels
already exist by the true ordinary rule.
The literal terminal cannot be among the first
five retained states: every proper head label
has a preceding nonzero represented state.
Thus all nonzero labels of the stages at issue
are proper \(D\)-roots. These are statements about
the exact compressed linear bank, not a new RK
tableau or a transfer of nonlinear order.

## 2. Both remaining chronological types are impossible at fixed knots

The paid §§3–5 of the five-head lemma leave two types:

1. The fourth retained state is active at **clock
   zero**, preceded by three distinct nonzero
   \(w\)-active states \(a,b,e\).
2. The first four retained states have distinct
   proper clocks and are active; the fifth is an
   unequal-amplitude repeat of the fourth clock
   \(t\), with the stated four-node scalar moments.

If an active zero occurs among the **first three**
instead, the fourth proper/nested-recurrence part of
that lemma applies, and its only permitted survivor
requires all four earlier labels proper, so that
placement is already excluded. In type 1 it is
therefore legitimate to use three proper nonzero
centers in the following comparison; no division
at an active zero is made.

In type 1, put \(V_3=(x-a)(x-b)(x-e)\), \(p=x V_3\).
Both \(p,xp\) have literal zero on the entire
prefix through the active zero. Write
\(U_1=Jp,\,U_2=J[xp]\).
Their affine and quadratic head error polynomials
have constant coefficient zero, because at the
physical retained active zero their actual
outputs and primitive values vanish and its
head is nonzero. At the first three proper
active clocks this gives
\[
                U_1=-\alpha x w,\qquad
                U_2=-x(\beta+\gamma x)w .
\]
The following nonzero determinant forces some
\(U_1\) value nonzero, so \(\alpha\ne0\). Thus the three columns
\(U_1,\ x U_1,\ U_2\) on \(a,b,e\) must be dependent.
The replay finds their determinant nonzero on
**every** unordered proper triple, contradiction.
This uses \(T(p),T(xp)\) at those first four
rows only and does not assume a fifth diagonal
or a fifth active amplitude.

In type 2, the lemma gives, for the distinct
first four proper clocks \(x_i\), monic hull
\(V_4=\prod_{i=1}^4(x-x_i)\), and
\(\rho_i=x_i/w_i\),
\[
 B_j=\sum_{i=1}^4 x_i^j\rho_i/V_4'(x_i)
                =\lambda\,t^{j+2}/(j+2),\quad
 0\le j\le5,\quad \lambda\ne0,\quad t=x_4 .
\]
Pair the polynomial \(V_4\) with these moments
through degree four. The left side vanishes
at all its nodes, while the right side is
\(\lambda J[xV_4](t)\).
This anchored primitive is nonzero for every
fixed quadruple and chosen center \(t\) on it,
another contradiction. The repeat may be dormant;
the old row contrast never divides by its head
amplitude. This proves the stated disjoint
invariant forward exclusion.

## 3. Exact arithmetic

```sh
bash replay.sh
lean -j1 M5InvariantFixedPrefix.lean
sha256sum -c SHA256SUMS
```

At each of four completely split places the
runner verifies the six proper roots and checks
all 20 triple determinants and all 60 quadruple
primitive contacts. The exact integral multiplied
by a common denominator is independently evaluated
on integer lifts by Horner; modular elimination
and integer Bareiss agree, with optional FLINT
also comparing every triple determinant.
Only fixed Lobatto roots and unit primitive
denominators are specialized, never any original
stage, head coefficient, or matrix entry.
The module checks the cleared affine comparison
and primitive degree arithmetic. The structural
transfer to the actual numerical matrix and the
old five-head recurrence are mathematical.
