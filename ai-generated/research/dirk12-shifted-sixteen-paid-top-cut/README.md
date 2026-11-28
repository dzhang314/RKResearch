# The true early-clock mixed cut closes sixteen fixed shifted-late banks

This excludes sixteen specified symmetric late meshes in the
regular shifted one-head, nine-body, twelve-scalar-site route
over \(S=\mathbb Z[1/12!]\). It is **not** a lower bound for
18-stage DIRK12. The old copy pairs are \((5/8,3/8)\) and
\((5/6,1/2)\) in the explicit data. Both old banks have the
full top error band \(X(X-z)(X-u)P_{\le3}\) and two actual
causal whole copies, not merely two scalar evaluation means.
The copies remain the first two forward suffix rows (last
in reverse). Later bodies and the two copied rows may be
ordered arbitrarily within those requirements.

Write \(Y=1-X\), \(I(F)=\int_0^1 F\),
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\), \(t=1-h\) for
the proper reverse head \(h\), and
\(\mathbf{\varepsilon}=\mathbf{\Delta}+(\mathbf W_3-t^2\mathbf W_1)/6\).
The necessary paid low equations and top pairings are those
of the shifted-ε companion. The first actual body has
nonzero \(\Delta_a\), so \(a=2h-1\); the actual shift
vanishes on the terminal, \(h,a\), and the second body \(b\).
In particular we assume **\(\varepsilon_a=\varepsilon_b=0\)**,
not that \(\Delta_b\ne0\). The permitted \(\Delta_b=0\)
possibilities, including \(y_b=-t\) and zero scalar score,
are retained. The late seven \(C\) and the 12 distinct
rational scalar nodes and signed weights are actual, with
scalar order through degree eleven. The shifted rule is
\(K\mathbf{\varepsilon}=\mathbf y\odot\mathbf{\varepsilon}/2\),
\(\sum x_i^j\varepsilon_i=-t^2 I(X^jY)/6\) for \(1\le j\le8\).

## First cut: pay the literal first two late positions

In all sixteen listed meshes, each rational late
\(\varepsilon_i\ne0\) (normalize by \(-t^2/6\) and check
its seven-site cardinal integral). There are five unmerged
ordinary late bodies. Let \(c\) precede \(d\) as the first
and second of these in the actual reverse order, and let
\(C_5\) be the monic polynomial on the other five late
sites (including both copies). Put \(f=XC_5\), which is in
the full actual top band. The known shifted mixed cut
requires the strict physical tap
\[
 k=K_{d,c}=\frac{cC_5(c)I(XY^3 C_5)}
                  {6dC_5(d)I(XY(X-d)C_5)}.
\]
The true low \(K\mathbf{\varepsilon}\) equation also fixes
\(K_{d,d}=y_d/2-k\varepsilon_c/\varepsilon_d\); both entries
are actual unmerged forward suffix entries after reversal
and transposition. They cannot be masked by a redirect.
All denominators in deriving these candidates are nonzero
in \(\mathbb Q\); payment in \(S\) is checked afterwards,
not assumed for any gap, output weight or rational ratio.

## Second cut: the undivided necessary early-time sum

Set \(e_1=3t+y_b\), \(e_2=2t^2+3ty_b\), \(e_3=2t^2 y_b\),
and
\(H(Y)=Y(Y-t)(Y-2t)(Y-y_b)=Y^4-e_1Y^3+e_2Y^2-e_3Y\).
The vector \(\mathbf{\Xi}=\mathbf w\odot H(\mathbf y)\)
vanishes on the four actual early rows. Write \(J_j=I(fY^j)\).
The paid low identities give
\[
 \begin{aligned}
 K\mathbf W_1&=\mathbf W_2/2,\\
 K\mathbf W_2&=\mathbf W_3/3+(t^2/6)\mathbf W_1+
       \mathbf{\varepsilon},\\
 K\mathbf W_3&=\mathbf W_4/4+(t^2/4)\mathbf W_2+
       (3/2)\mathbf y\odot\mathbf{\varepsilon} .
 \end{aligned}
\]
Use \(\mathbf W_4=\mathbf{\Xi}+e_1\mathbf W_3-
 e_2\mathbf W_2+e_3\mathbf W_1\) and take the reference
\(\mathbf y\odot\mathbf{\Xi}/2\) on the supported late action.
The shifted moments cancel the terms \(t^2 W_2,t^2 W_1\)
in the two paid readouts. The reference value of
\(\langle\mathbf f,K\mathbf W_4\rangle\) is consequently
\[
 e_1 J_4/4-e_2 J_3/3+e_3J_2/2+
    (J_5-e_1J_4+e_2J_3-e_3J_2)/2
 =J_5/2-e_1J_4/4+e_2J_3/6.
\]
The desired total is \(J_5/5\), so the required change is
\(q_4=-3J_5/10+e_1J_4/4-e_2J_3/6\). The corresponding
required change for \(K(\mathbf x\odot\mathbf{\varepsilon})\)
is \(q_\varepsilon=-t^2 J_3/36\), already shown by the
exact shifted mixed equation.

Because both test inputs are zero on the earlier four rows,
only the single actual first-to-second late row variation
contributes to either change. Via the low shifted equation
the ratio of their row directions is
\(\beta=(\Xi_d/\varepsilon_d-\Xi_c/\varepsilon_c)/(d-c)\).
This is an identity of linear responses even if the actual
change is zero; do **not** divide by \(k,J_3\), or any
weighted pairing. Let \(C_7(X)=\prod_{r\in C}(X-r)\) and
\(\nu_{r,j}=I(X[C_7(X)/(X-r)]Y^j)\).
The actual cardinal scalars at the full twelve distinct
sites give \(\Xi_r=I(X[C_7/(X-r)]H(Y))/(r C_7'(r))\),
and the shifted weight is
\(\varepsilon_r=-t^2\nu_{r,1}/(6r C_7'(r))\).
Thus with
\[
 D_j=\frac{\nu_{d,j}/\nu_{d,1}-\nu_{c,j}/\nu_{c,1}}{d-c},
\]
we have \(D_2=-1\) by \(I(XYC_7)=0\), and
\(\beta=-6(D_4-e_1D_3-e_2)/t^2\). Both unit and nonunit
actual scalar output weights are allowed; none was inverted.
Combine the two real paid mixed conditions as
\(q_4-\beta q_\varepsilon=0\). All \(e_2\) terms cancel, leaving
\[
 \boxed{\quad e_1\bigl(J_4/4+D_3J_3/6\bigr)
             =3J_5/10+D_4J_3/6.\quad}
\]
This is the undivided necessary equation through all zero
branches. Zero coefficient with nonzero right side is a
contradiction; zero on both sides gives no constraint.
Neither zero-coefficient case happens in the evaluated
surviving paid directed pairs. If the coefficient is
nonzero, its quotient must be **paid** because
\(e_1=3(1-h)+(1-b)\) is an actual sum, unlike a quotient
of unknown scores. When paid, it fixes \(b=4-3h-e_1\)
literally. Both top derivations pay only scalar degree
at most eleven and shifted moments through eight.

## Complete finite arithmetic, once both real mixed cuts are applied

The paired directions in the sixteen input meshes give
320 ordered first-two possibilities. Exact arithmetic
rejects 222 unpaid strict taps, then 31 unpaid literal
second diagonals. Of the remaining 67, exactly 55 force
an unpaid early sum. The surviving 12 ordered directions
occupy six meshes, with the sole allowed sum \(153/98\)
for each of three denominator-eight meshes and \(87/32\)
for each of three denominator-twelve meshes. In particular,
the two additional meshes not exhausted by a stand-alone
doubled-pin check have no paid sum here at all. There is
no need to reduce a coincident scalar weight or decide
its physical split at the exceptional primes 31,43,421.

For each of the six remaining meshes the doubled-pin
argument is an all-height head enumeration. Put
\(P_9=X(X-1)C_7\), \(\kappa=I(XP_9)\). If \(r,2r-1\)
are both fixed pins, the actual degree-ten test
\((X-b)P_9\) gives \(v_p(h-r)\le v_p(\kappa)\) at every
outside prime: only the two paid \(h,a\) reads can remain,
and their gaps to the two fixed pins are equally divisible.
Parity gives \(I P_9=0\), so this bound is independent of
\(b\). The pinned pair gaps here are units and the six
fixed sets have at least two more such doubly pinned
slots than there are outside prime divisors of \(\kappa\).
Therefore two \(h-r,h-s\) must be units; scaling by their
fixed unit difference gives the complete signed S-unit
census (1137 ratios from the published complete count of
190 positive primitive triples). Both the arithmetic
counts and the full proof of this method are in the
separate exact source notes. No output signs or
assumption about every gap being a unit are used.

After \(b=4-3h-e_1\), 787 literal distinct clock triples
remain in total, of which only **three** have a paid
scalar rule. None pays the actual head/first body taps,
explicitly printed as \(w_h t/(2w_1),w_a t/(2w_1),w_a t/w_h\)
in the reference transcript. All three have \(w_b=0\). At the
first chronological proper head the required actual terminal
taps are \(-277943643/10389610,23409/12866,-64547/31642\),
with outside factors \(103· 131,919,13· 1217\) in their
reduced denominators, respectively.
There is no need to omit a silent \(w_b\) or divide by it:
the arithmetic retains all moving second weights, and the
failure already occurs at the first head/body. Hence all
sixteen fixed shifted meshes are excluded at all heights,
without a claim on any other late set or on a second
physical body with \(\varepsilon_b\ne0\).

Run `python3 -B shifted-top-e1.py` then `python3 -B
finish-shifted-16.py`. The first generates the exact
shape data and retains each undivided consistency case.
`DIRK12ShiftedEarlySumCore.lean` checks the two cleared
mixed cancellations and the affine clock propagation on
Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The
step connecting these to the real rooted and causal
structure remains mathematical; this is not a native
global stage lower bound.
