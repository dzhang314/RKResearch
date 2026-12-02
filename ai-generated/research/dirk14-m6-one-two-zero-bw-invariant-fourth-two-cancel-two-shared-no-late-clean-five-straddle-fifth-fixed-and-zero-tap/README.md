# Real DIRK14 M6 (1,2): exact fixed fifth-clock and vanishing combined-gap-tap tests

**Scope and input.** Use the true *four proper reverse
opening contacts* of the
[clean-four straddle computation](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-straddle-solitary-gap-exclusion/README.md):
the distinct true proper Lobatto labels \(a,b,c,r\), original
normalized cubics \(D_a=a^3/6,\ D_b=X,\ D_c=Y_*,D_r=Z\),
true \(P=P_4=L=0\), exact monic projector and unit guards.
The first strict proper tap is nonzero as in that input.
Let \(s\) be either remaining true distinct fixed proper
label, without any numerical sorting. We prove three
independent exact scalar guards using that same opening.
Using them to handle a new physical chronology requires
earning the original input above and, where specified, the
actual fifth-diagonal comparison. No physical outside head
or signed amplitude is assumed to be nonzero by this
arithmetic leaf alone.

## 1. A fixed fifth label is not a first live gap clock

With the true calibrated \(H,K_1,L_4,L_5\) and
proper tap polynomials \(g_t\), set
\[
   G(x)=K_1(x)-xH(x)-\sum_{t=a,b,c,r}g_t(x)D_t(t-x).
\]
Then \(G(s)\ne0\) over the original coefficient field.
The exact residue test below works with **all** openings,
including the two pure cubic families, and both choices
of \(s\) for each quartet. Hence an actual first signed gap
raw on this fixed fifth label could not satisfy the required
true \(G(s)=0\). This does not require any measured degree-six
comparison at a fifth row sharing a local core.

## 2. Both pure-family fifth diagonals are nonzero if the family persists

Let \(q_5(y)=y\prod_{t=a,b,c,r}(y-t)\), \(I\) the primitive
anchored at zero, and \(J\) the measured cubic defined by
\(D_t J(t)=-I q_5(t)\) at the initial four proper rows.
Suppose a true fifth row satisfies
\(\delta_s q_5(s)=I q_5(s)+D_s J(s)\).
On one of the two exact pure families \(D_t=\gamma_\nu t^\nu\),
\(\gamma_\nu=a^{3-\nu}/6,\ \nu=1,2\), whenever
\(D_s=\gamma_\nu s^\nu\), the real diagonal is
\[
       \delta_s=(5s-a-b-c-r)/30\quad(\nu=1),\qquad
       \delta_s=s/6\quad(\nu=2).
\]
Indeed \(I q_5(y)/y^\nu\) is an honest polynomial (the
primitive starts in degree two). The polynomial
\(I q_5(y)/y^\nu+\gamma_\nu J(y)\) vanishes at all four
initial labels, so \(\gamma_\nu J\) is minus its ordinary
primitive quotient's remainder of degree at most three
modulo \(\prod_t(y-t)\). The leading coefficient of
\(I q_5\) is \(1/6\) and its degree-five coefficient is
\(-\sum_t t/5\). Thus the ordinary polynomial quotient
in degree \(\nu=1\) is \(y/6-\sum_t t/30\), and in
degree \(\nu=2\) is \(1/6\). Substituting at \(s\) and
multiplying by \(s^{\nu-1}\) gives the displayed values.
Both are nonzero: \(s\ne0\) is a proper fixed root, and
the first fixed numerator is checked in all 720
placements. Its arithmetic is independent of \(X,Y_*,Z\).

## 3. A zero combined gap tap cannot leave one outside residue donor at zero fifth diagonal

Suppose the actual fifth diagonal is zero and its
original scalar comparison \(q_5\) has no local term
at its proper row. Then its normalized cube is
\(D_s=-I q_5(s)/J(s)\), where the unit \(J(s)\) is
checked at every opening. Define \(W_0,W_1,W_2\) from
the actual calibrated signed targets and the five scalar
moments as in the pinned outside and solitary proofs.
If only one net outside gap donor of clock \(\xi\) remains
in those measurements, it gives
\[
          W_k=-\omega \xi^k,\quad k=0,1,2 ,
\]
with no assumption on \(\omega\). Hence
\(U(\xi)=0\) for \(U(x)=W_1-xW_0\).
If its own genuine zero-prefix scalar \(q_5\) comparison
also gives \(J(\xi)=0\), the padded \((3,1)\) Sylvester
determinant of \(J,U\) must vanish in characteristic
zero. The test below proves it is nonzero in all
openings. No division by \(\omega,W_0,U(\xi)\) or any
outside clock is needed, and no degree drop is lost.
In particular it is applicable when several
same-clock actual signed taps into the fifth exactly
cancel instead of being a single nonzero tap.

## 4. Fixed field and two independent modes

At each of the two complete split places \(202751,202987\)
the pinned monic-opening proof makes actual \(X,Y_*,Z\)
integral with the checked unit denominators. The two
modes recover them at **all** algebraic residue roots of
the original degree-nine projector. The special
fixed \(s\), first four labels, all interpolation
denominators and their pairwise differences are already
units. Thus the coefficients of \(G,J\) and their fixed
evaluations are integral. The replay independently
verifies \(J(s)\) and \(-I q_5(s)/J(s)\) are units, so
the actual fifth taps and \(W\) in §3 are integral in
the extended place too. None of the three tests reduces
an unearned proper rate, unknown gap clock or signed
amplitude. An original zero quantity or determinant
would have zero residue, contrary to these complete
checks.

Standard mode factors the projector and computes all
results in each full factor field. It constructs \(J\)
by the genuine scalar comparator combination with
the elementary symmetric coefficients. Direct mode
uses the square-free quotient with independent
Gaussian moment solves and measures \(J\) from the
four primitive contacts. Both verify those contact
identities and genuine fifth zero self tap, then use
different exact padded determinants (Gaussian versus
signed subsets) and norms. Both cover 720 fixed fifth
placements and 3600 algebraic opening/fifth contacts
per prime. They pin and replay the preceding exact
opening and its reconstruction. No compiler or
approximate root is used.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
