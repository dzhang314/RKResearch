# Exact first-gate ingress for a physically rough seventh reverse row

This is a new stage split \(F_8/R_7/S_7-2=20\), not another eighth scalar-clock fit. It uses the unique seven-node Lobatto rule exact through scalar degree eleven, a genuine eight-row dense-order-five forward head, and the six old reverse rows from the [22-stage construction](../erk12-twenty-two-real-lobatto/README.md), with a seventh physically rough old row on that mesh. Common endpoint folds use silent scalar columns; the reverse scalar origin is the zero row. Keeping the seven signed identifications and the two endpoint folds gives the intended count \(8+14+7-9=20\).

This packet certifies 360 passing exact fourth-word first-receiver gates. The [actual literal 20-stage order-eleven anchor](../erk12-twenty-f8-r7-lobatto-eleven/README.md) and [separate ordinary-twelve obstruction in this fixed old-six family](../erk12-twenty-f8-r7-lobatto-fifth-lock/README.md) are separate. The first gate itself is not an ordinary stage bound.

## First-receiver algebra on the literal old rows

Write \(I_y f=\int_0^y f\), \(C\) for actual clock multiplication,
and \(L\) for the old strict integration matrix. The supplied
six-row family has rough old clock \(a\) among the six nonzero
Lobatto nodes and mixed old clock \(r\) among the four nonmidpoint
interior nodes. In every such bank the 15 actual words in \(C,L\)
of lengths zero through three span all six coordinates, and the
cubic decoder \(D_6\) maps them exactly to their nominal polynomials.
Every actual fourth deficit
\(\sigma(W)=w-D_6W_{\rm old}\) is in one verified rank-two plane.

Append a strict row with incoming tap vector \(A_7\) and prescribed
clock \(u\) among the seven mesh nodes. Its actual value on a word
\(C^\nu L W'\) is \(u^\nu A_7W'_{\rm old}\); on a pure clock word
\(C^d\) it is \(u^d\). These are affine expressions in the actual
six taps and use no nominal substitution for old stages.
The only way to change the old decoder is
\[
 D_7(v)=D_6(v_{\rm old})+J(Y) Z(v),
 \qquad Z(v)=v_7-\pi(v_{\rm old}),\qquad \deg J\le3,
\]
where \(\pi\) predicts the seventh profile on all 15 low words.
Indeed, the projection of the true low span onto the old six
coordinates is already surjective. If the augmented profiles
raise the rank to seven, \(D_6\) extended by ignoring the extra
coordinate is the only decoder and cannot pay the first requested
fourth primitive. Otherwise the annihilator of those profiles
is the line \(Z\), and its predictor \(\pi\) is uniquely fixed
by a measured low basis. The checker imposes prediction on
**every** low word, not just on that basis.

Take the actual first interior reverse scalar receiver at
\(\ell\in(0,1)\). It has no earlier scalar observations.
To make all fourth-word primitives truthful there, the necessary
and sufficient identities in this chart are
\[
 Z(W)=\tau I_\ell\sigma(W)\quad\text{for all 16 words of length four},
 \qquad \tau=1/I_\ell J\ne0.
\]
The old plane contains \(Y^2(Y-1)^2\), whose integral is nonzero
at every such \(\ell\), so \(I_\ell J=0\) would not be an omitted
solution. Eliminating \(\pi\) on its fixed six-word basis leaves
one exact affine system in six physical taps and \(\tau\).
If one retains the two old endpoint observations, set
\(J(Y)=Y(Y-1)(A+BY)\); the prescribed nonzero \(I_\ell J\) is
one independent linear condition, leaving one parameter.

The choices exhaust \(6\cdot4\cdot7\cdot5=840\) labelled cases
for \(a,r,u,\ell\), allowing any old repeated clock. The exact
replay certifies **300 unique affine solutions and 60 affine
lines** with at least one nonzero-\(\tau\) solution, for a total
of 360 passing labels. It also checks the narrower case in
which the new row is genuinely cubic-truthful: on the
clock-prefixed quartic words, this would give
\({\rm ev}_{u}\sigma=\tau I_\ell\sigma\) on the measured
rank-two plane. Not one of the 840 label choices satisfies
this proportionality with \(\tau\ne0\). The roughness is a
physical change, not just a decoder choice.

## Reproduction

Requires Python and the pinned
[22-stage reverse constructor](../erk12-twenty-two-real-lobatto/build22.py)
(public commit 61b94f33). The receipt records the exact first-gate
fibre counts and the ordered census digest.

    sha256sum -c MANIFEST.sha256
    python3 -B ingress.py
