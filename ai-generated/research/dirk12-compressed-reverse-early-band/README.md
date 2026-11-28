# Two exact early reverse-band reductions for a 12-site compressed DIRK12 suffix

These are construction constraints and exact scoped negative
checks, **not** an 18-stage upper or lower bound. Use the new
nine-row compressed old bank, two full size-seven copies in
the first forward suffix positions, and twelve distinct
rational scalar sites including 0 and 1. With eleven virtual
suffix rows the intended complete width is \(9+11-2=18\).
The matrix, scalar weights, clocks and signed offset
\(\boldsymbol\Delta\) must be over \(S=\mathbb Z[1/12!]\); signed
weights are allowed. The scalar quadrature pays degree eleven,
and \(\sum_c c^j\Delta_c=-I(X^j(1-X)^3)/6\) for \(1\le j\le 8\).
Let \(\mathbf W_j=\mathbf w\odot\mathbf y^j\), \(\mathbf y=\mathbf1-\mathbf x\).
As usual, the actual low five reverse action targets are
\[
 (K\mathbf W_0,K\mathbf W_1,K\mathbf W_2,K\mathbf W_3,K\boldsymbol\Delta)
 = (\mathbf W_1,\mathbf W_2/2,\mathbf W_3/2+\boldsymbol\Delta,
    \mathbf W_4/2+3\mathbf y\odot\boldsymbol\Delta/2,
    \mathbf y\odot\boldsymbol\Delta/4).
\]
Any later construction still has to prove the two top mixed
identities, actual causal whole merges, all rooted conditions
and exactness, not just these early equations.

## Two proper heads and eight body positions

With eight proper body positions, the eight signed moments
uniquely specify the offset through cardinal integration
for the measure \(-X(1-X)^3/6\), with no extra nodal moment.
Start the reverse chronology with 1 and two proper heads
at reverse times \(y_h,y_k\), where both offsets are zero.
For the first genuine body \(c\), \(K_{cc}=y_c/4\) is forced
by its nonzero \(\Delta_c\) and literal chronology. Testing
\(P(Y)=Y(Y-y_h)(Y-y_k)\), whose predecessor contributions
are zero, yields
\[
 w_c y_cP(y_c)/4 +(3y_c/2-y_h-y_k)\Delta_c=0.
\]
With \(B=\prod_{a\mathrm{\ body}}(X-a)\) and
\(\nu_{c,j}=I(X B/(X-c)\,Y^j)\), this is equivalently
\[
 (y_h+y_k)(3y_c\nu_{c,2}-2\nu_{c,3})
   =y_hy_k\,3y_c\nu_{c,1}.
\]
When the displayed coefficient is nonzero it sets the sum
\(1/y_h+1/y_k\) exactly. For a zero first \(\Delta_c\), the
first diagonal is not forced by this argument, and the AP
scout keeps that branch separately. The first two proper head
rows, on distinct nonzero clocks and with nonzero literal
scores, still need their physical terminal taps
\(w_hy_h/(2w_1), w_ky_k/(2w_1)\). They are not paid merely
because clocks and scalar weights are paid.

The AP script exhaustively checks sets of twelve scalar
labels lying in each integer window of prescribed width,
divided by a common integer, including 0 and 1 and selected
body copy ratios 5:3 and 10:3. For width 13 (maximum gap 12),
73 seeds pass the scalar/nontrap gate, but all fail at least
one physical terminal tap. For width 16, 1459 pass that
scalar gate, of which 1141 have unpaid raw scores or offsets
and the remaining 318 fail a terminal tap. These are finite
mesh checks, not a restriction to unit gaps in the mathematical
construction. The actual suffix fitter uses the 5 low and 8
mixed equations over the paid localization with explicit
integer Smith row and column transformations, verifying any
putative returned solution against the original equations.
The surveyed seeds never reach a successful top fit.

## One proper head and a free nine-body offset mode

With only one proper head at reverse time \(p\), the nine
body slots allow one freely adjustable signed offset. Let
\(a\) be the first genuine body. Apply the two low action
combinations corresponding to \(Y(Y-p)\) and \(Y^2(Y-p)\).
The reverse self coefficient is \(y_a/4\) when nonzero
\(\Delta_a\) is assumed. Subtracting \(y_a\) times the first
read from the second gives \((y_a-2p)\Delta_a=0\). Thus
\(y_a=2p\) and \(\Delta_a=-w_a p^3\). Fix this literal
score and integrate on the other eight body sites to satisfy
all eight offset moments; the new weight correction on their
cardinal basis is the actual evaluation score \(a\Delta_a\).
The head terminal tap is \(w_h p/(2 w_1)\), and the two
strict first-body taps to the terminal and head are
\(w_a p/(2 w_1)\) and \(w_a p/w_h\), respectively.

For the second body \(b\) at reverse time \(y\), put
\(w=w_b,g=\Delta_b\). The vectors
\(U_2=\mathbf W_2-p\mathbf W_1+2\boldsymbol\Delta/p\) and
\(U_3=\mathbf W_3-p\mathbf W_2+4\boldsymbol\Delta\) vanish on
all its real predecessors 1, \(h\), and \(a\). Testing them
leaves only the actual diagonal. The determinant of these
two equations, multiplied by \(2p\), is
\[
 g(y-2p)(6g-p^2wy+wy^3).
\]
Distinct clocks give either \(g=0\) or
\(g=wy(p^2-y^2)/6\). In the second branch with \(g\ne0\),
the literal diagonal is \((y-p)/4\), and its coefficient to
first body \(a\) must be
\(w y(y-p)(p+y)/(24w_a p^2)\). The core module checks the
cleared determinant and both diagonal equations over a
generic core commutative ring (Lean 4.34.1–4.37.0-rc1).

The AP survey produces 14 and 36 seeds satisfying the two
body scalar gates, signed moment and paid terminal/offset
checks. There is only one literal paid first-body row, at
\(a=3/2\) following \(h=5/4\), with copies \(5/8,3/8\).
Its forced next body is \(b=11/8\). The first terminal tap is
\(185/1701\), and the two paid first-body taps are
\(481/112266,-13/1320\). But the required strict second-body
tap to \(a\) is **\(35/208\)**, unpaid at 13. This fails
before any later chronology or top mixed fit can help.

## Exact one-late-node release and its free fibre

Keep \(h,a,b\) and both copy clocks fixed, release a later
body node \(x\), and let \(w_i\) denote the true scalar
cardinal scores. For fixed \(i\ne x\), \((i-x)w_i\) is
an affine polynomial of \(x\). The score \(\Delta_a\)
comes from \(-p^3 w_a\); the contribution of
\(\Delta_a\) to \((b-x)\Delta_b\) contains the factor
\(a-x\) and cancels that same denominator. The other
contribution to \((b-x)\Delta_b\) is a primitive read with
one factor \(X-x\). Thus either second-body gate remains
an **affine polynomial in the actual released clock**
after clearing \(b-x\), even if an individual gap is not
an \(S\)-unit. This argument allows exact linear solution
or detection of the identically zero cases.

The width-13 one-node scout evaluates 61,680 projected
fibres (each with both second-body branches). It finds
3,735 paid new-node records and 238 paid scalar rules
before the literal head/first-row payment, leaving only
the same failing AP seed above (recovered from a different
AP input mesh). The two identically zero records are the
same genuine free fibre, with \(h=2/3,a=1/3,b=5/12\),
copies \(5/6,1/2\), and \(\Delta_b=0\). The 11 fixed
scalar sites are \(\{0,1,1/12,1/4,1/3,5/12,1/2,2/3,3/4,
5/6,11/12\}\). The actual score at \(x\) has numerator
\(I(\prod_{t\mathrm{\ fixed}}(X-t))=1/109486080\), an
\(S\)-unit. Therefore every gap to the fixed sites must be
an \(S\)-unit. In particular \(x,1-x\) are units; the
complete signed two-term \(S\)-unit census from the
published [190 positive primitive triples](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations), followed by
the other fixed gaps, leaves exactly \(1/6,7/12,5/4\).
None pays the literal terminal, first-body and zero-offset
second-body taps together. This free fibre is closed at
**all heights**, unlike an AP or fixed-axis scout.

Releasing two later nodes instead gives the exact cleared
symmetric equation \(c_0-c_1(x+x')+c_2xx'=0\). When
\(c_2x-c_1\ne0\), the second late clock is uniquely
\((c_1 x-c_0)/(c_2x-c_1)\); at a singular nonzero
factorized pencil there is a fixed late clock and a free
one. This reduces the dimension for a further search,
without purporting to classify all remaining widths. In the near paid-first seed,
20 pencils with a released-node numerator/denominator height at
most 100 leave two paid scalar rules and no paid first-row
continuation. Across the 14 width-13 initial seeds, 300 pencils
at height at most 40 leave 77 paid scalar rules and no paid
first-row continuation. These are bounded scouts only.

The Python scripts regenerate the exact clocks, score
and paid chronology tests; SymPy is used only in the
optional integer Smith fitter. No floating-point fitting or
formal order-twelve claim is used here.

Replays: run `two-head-ap.py --width 13` and `--width 16`, then
`two-head-suffix.py ap-candidates-13.json` and its width-16 analogue.
Run `one-head-ap.py` for both widths and pass the corresponding
`one-head-ap-candidates-N.json` to the same suffix fitter. For the
projected affine and exceptional fibres use `one-head-offmesh.py`,
`one-head-free.py`, and the direct `verify-one-head-near.py`. The
two-late scouts use `one-head-two-release.py --height 100 --near`
and `--height 40` after the width-13 one-head input is regenerated.
