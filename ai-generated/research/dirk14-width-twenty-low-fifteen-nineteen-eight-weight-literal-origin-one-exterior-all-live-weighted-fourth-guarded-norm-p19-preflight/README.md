# Bounded p19 guarded norm values and synthetic transforms

The three bounded modes below were run exactly as recorded. The values and direct modes
evaluate exactly the 16 already verified cubic parameter orbits from the
[pilot](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot/README.md).
The transform mode uses a known synthetic polynomial only. It performs no
genuine norm interpolation. No new residue-degree, stage, or norm factorization
conclusion is asserted. The two value modes match every recorded value;
the separate synthetic inverse test recovers the known polynomial exactly.

## 1. Polynomial inputs and earned guards

Use the same first weighted fourth, earlier-ghost DIRK14 chart as the
[complete cubic-residue baseline](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete/README.md).
The fourth and third proper clocks in original units are \(r,u\), with
\(a,b\) the other earlier clocks. The exact two cubics \(M(D),F_u(D)\)
vanish at the actual diagonal \(D\). Let \(R=\operatorname{Res}_{3,3}(M,F_u)\)
be the padded determinant. The exact polynomial factor used here is
\[
             B=r^{10}(r-u)^4(r-a)^2(r-b)^2(u-a)(u-b)u .
\]

* Under \(D=r\delta\), the two cubics have factors \(r^3\)
  each and coordinate change contributes \(r^9\) to the
  padded determinant. In the divided pair, at \(r=0\)
  the \(S_i/r,V_i/r\) share \(1-2\delta\), since \(E_i=2P_i\);
  the first two divided F terms use \(S_u/r\) and its
  last term carries \(r^2\). Thus the divided resultant
  vanishes there as well, earning \(r^{10}\).
* At \(r=a\), with \(\epsilon=r-a\), \(M\in(\epsilon,D)^2\).
  The specialized \(F_u\) has simple root \(D=0\) over the
  generic remaining-clock field; its derivative is
  \(r[-(r-u)E_u](r\widehat\Gamma)(u-r)\).
  It is nonzero for \(r=a=1\) and distinct negative \(b,u\),
  by \(E_u>0\) and strict moment Gram determinant for a
  constant-sign density. The formal simple root lifts into
  \(\epsilon K[[\epsilon]]\), and evaluating M there pays
  \(\epsilon^2\) in the split resultant. Symmetry gives
  the analogous squared factor for \(r=b\).
* With \(\epsilon=r-u\), both cubics lie in
  \((\epsilon,D)^2\); the first F term has
  \(S_u(D+u-r)\). Substitute \(D=\epsilon y\)
  and divide both by \(\epsilon^2\). The difference between
  the scaling and coordinate determinant powers is \(12-9\).
  Both divided cubics lose their leading term at \(\epsilon=0\),
  so their common padded infinity gains a fourth power.
* At \(u=a\) or \(u=b\), the two equal \(S_i\)'s satisfy
  \(V_i=-u_i\tau''(u_i)S_i\). Thus M and F share the
  generically nonconstant affine \(S_u\) (the last F term
  loses \(\tau'(u)\)). At \(u=0\) the u-summand of M is
  absent, \(V_u=-2\tau'(u)S_u\) in the others, and F
  still has \(S_u\) since its last term vanishes. Each
  specialization earns the respective simple factor.

The distinct monic linear factors can be divided out over
\(\mathbb Z[1/(420\cdot6435)]\), with no new denominator.
At a cubic residue above 19 all seven hull roots are distinct
and nonzero by the pinned degree-2/10 critical factorization
and \(W_t(0)=-8+7t\). Hence every evaluated B factor here is
a unit. A zero is logged with the exact role data and stops the
test; this draft never assumes safe division on any other grid.

A sufficient uniform bound for the eventual norm can be earned
without an attained-degree claim. The raw separate bounds on R
are \(66,30,27,27\) in \(r,u,a,b\). At \(r\) infinity put
\(D=r\delta,\epsilon=1/r\); \(M/r^{12}\) has order at least
three in \((\epsilon,\delta-1/7)\). In \(F_u/r^{13}\)
the first two terms factor as \(S_u/r^4\), of reduction
\(1-7\delta\), times a polynomial with leading term
\((1-7\delta)(6\delta-1)/1260\). The latter follows from the
leading moments \(1/(j+5)\) and shifted Gram. The last
term has order at least \(\epsilon^3\). Thus the coordinate
change \(\delta=1/7+\epsilon y\) earns resultant order
\(3\cdot3+3\cdot2-9=6\), so the raw r-degree is at most 60.
After dividing B the separate bounds are \(42,23,24,24\).
The symmetric product \(\mathcal N(T)=\prod(R/B)\) is
polynomial by the monic hull and the symmetric polynomial
theorem. At infinity only one hull root grows linearly; it
occupies 60 r, 60 u and 120 other-early slots. Therefore
\(\deg\mathcal N\le60(42+23)+120\cdot24=6780\).
The pinned t=0 exact residue witness has all padded determinants
and B factors nonzero, giving \(\overline{\mathcal N}(0)\ne0\).
No evaluation at t=0 is added here.

## 2. Exact value crosscheck on the existing 16 parameter orbits

The fixed cubic field and grouped split embeddings remain the
same as in the baseline. The values mode computes the padded
six-by-six determinant, then divides by the checked B.
The direct mode checks the normalized polynomial pair and
nonzero scale constants. For a full cubic \(f\), the padded
resultant against \(g\) is \(f_3^3\) times the multiplication
determinant of \(g\) in \(k[D]/(f/f_3)\).
Repeated roots and degree loss of g are both allowed. If only
g has full degree, swap with sign \((-1)^{3\cdot3}\).
If both top coefficients vanish, the padded value is zero,
not a division. The direct path removes the exact scale
factors and compares the **whole role determinant** against
the original Sylvester value in the same field. A zero R
conflicts with the independently known baseline on these
roles and is reported literally with the pair and guard
coefficients before stopping.

For each unordered group multiply its three selected-third
values. For a relative-Frobenius orbit of length d take the
product of its d successive field conjugates. It is not the
d-th power of a representative. This covers every role index
even when a group stabilizer changes the third choice.
Recover coordinates of each resulting norm value in the
fixed cubic field by a checked coordinate minor and verify
by re-embedding. The 16 samples contain 396 unordered-group
representatives and 1,188 selected-third determinants per
method, representing 6,720 raw roles. No new parameter value,
field above absolute degree 36 or alternate prime is used.

## 3. Independent, synthetic exact transforms

For a future reconstruction
\(H(T)=(T^{19}-T)\overline{\mathcal N}(T)\) has degree at most
6799, strictly below \(19^3-1=6858\). Its values at the 19
prime-field arguments are prescribed zero without evaluating
any bad quotient there. Cubic orbits and Frobenius conjugates
would supply every other value. That reconstruction is not
part of this pilot.

The transform mode instead constructs known sparse synthetic
input of degree 6780 and constant 5. It multiplies by
\(T^{19}-T\) and evaluates at the 6,858 powers of a checked
primitive cubic-field generator. Character orthogonality gives
coefficient j as the negative inverse-kernel sum. Bluestein
uses \(jk=\binom j2+\binom{k+1}2-\binom{j-k}2\) to reduce this to
one polynomial convolution with no primitive doubled-order
root. An independent mixed-radix \(2\cdot3^3\cdot127\)
transform uses 54 directly computed length-127 leaves.
Require equality in every coefficient, all coefficients in
the prime field, no support above degree 6799, and exact
division by \(T^{19}-T\) recovering the known synthetic input.
No actual RK norm value or factor scan is used in this mode.

The synthetic convolution has input degrees at most 6,857
and 13,714 and output degree at most 20,571. The mixed
transform has at most \(6858(2+3+3+3+127)\) twiddle terms,
besides power-table initialization. Each invocation has a
60-second hard cap. A timeout, guard failure or disagreement
stops; no retries or expanded scan are prescribed.

## 4. Verified bounded receipts

Both value modes match `expected-values.txt` byte-for-byte:
16 old cubic residue identifiers, 396 group representatives, 1,188
individual selected-third determinants and 6,720 represented roles.
Every observed marked/first-adjoint pair has full cubic degree;
there are no zero division factors or determinants. Their norm-coordinate
digest is `1746e3944afdfad46784ba8b29501bf9c01c15112d76d008bfea56902b84a54f`.

The separate synthetic transform matches `expected-transform.txt`.
Its two inverse methods agree on all 6,858 coefficients; the recovered
degree-6799 numerator divides by \(T^{19}-T\) exactly to give the
known degree-6780 polynomial, including its constant 5. Observed wall
times were 0.695 seconds for values, 1.231 seconds for direct, and 1.341
seconds for the synthetic transform. This is not a genuine norm interpolation
or a new parameter residue exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash preflight.sh values | diff -u expected-values.txt -
bash preflight.sh direct | diff -u expected-values.txt -
bash preflight.sh transform | diff -u expected-transform.txt -
~~~
