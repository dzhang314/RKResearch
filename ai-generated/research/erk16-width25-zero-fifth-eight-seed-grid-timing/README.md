# Normalized eight-seed ERK16: fixed-grid chronology on both ends

Use the
[normalized eight-label zero-fifth chart](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
of original strict explicit width-25 ordinary order sixteen,
with actual pure ranks \((5,6,8,10)\) and zero fifth fit.
We work over characteristic zero or \(103\).
Each physical seed pair has one output-bearing and
one zero-output stage, the numerical \(b\)-pools are at
the nine-node Lobatto grid, and every output-bearing
row has zero actual \(F_8\) pure read.

Every seed pair must have at least six later nonterminal
internal outputs **after its earlier physical representative**.
Thus each of the seven nonorigin pairs has a representative
before the second nonorigin output. In the zero-blind-tap
arm of the
[normalized suffix proof](../erk16-width25-zero-fifth-eight-seed-suffix/README.md),
all seven internal zero-output seed rows precede even the
first nonorigin output. These restrictions do not exclude
the remaining eight-seed chart.

## 1. True paired reverse read

Write \(y=1-c\) and let the seven internal reflected
Lobatto labels be the roots of the monic beta
polynomial \(D=J_7\) for weight \(Y(1-Y)\).
The other two output labels are the original origin
at \(1\) and the terminal at zero.
For a seed pair \(i<j\) with reflected clock \(a\),
opposite \(d\)-entries and output-pool mass
\(\mathcal B=b_i+b_j\ne0\), add the two actual
reverse primitive rows of degrees \(k+1\),
\(0\le k\le5\). Their residuals lie in
\(dK[Y]_{\le5}(y)\) by the original
[paid reverse port](../erk16-paid-physical-weak-ingress/README.md)
and the full normalized band. They therefore cancel
exactly in the sum on this pair. The result is
\[
   \sum_{\ell>i} b_\ell y_\ell(A_{\ell i}+A_{\ell j})\,y_\ell^k
                    =\mathcal B\, I_{0,a}(Y^{k+1}),
                                \qquad 0\le k\le5 .
\]
The entries \(A_{\ell j}\) at \(\ell\le j\) are
literally zero when appropriate, by strictness.
The origin cannot contribute on the left, nor the
terminal when it is multiplied by \(y_t=0\).
Thus only physically later internal outputs can
contribute, all on this fixed seven-root grid.

If at most five such outputs were available, choose
a size-five subset of the internal labels containing
their numerical support. Its monic hull times \(Y\)
has zero left read in the displayed actual equations,
so its integral on \([0,a]\) would vanish.
The replay checks all \(8\binom75=168\) such
integrals, with \(a=1\) or one of the seven roots,
and every one is nonzero at \(103\). This proves
the required minimum of six later internal
outputs, without assuming any reverse tap sign.

With only seven nonorigin output-bearing rows,
there are at most five later internal outputs
at or after the second such row. The earlier
representative of every internal seed pair is
therefore strictly before the second nonorigin
output. At least six of those seven representatives
are the zero-output copies (at most one can
be the first nonorigin output itself). In the
nonzero-common-blind-tap arm the previous suffix
result places at least four distinct physical
blind predecessors before the first nonorigin
output. Together with the original origin and
the first nonorigin output, the second nonorigin
output is then at least physical stage thirteen.

## 2. The first forward output with zero blind taps

Now assume the entire actual blind restriction
vanishes at the output-bearing rows. Every numerical
input into a nonterminal output is then one
of the eight forward seed labels (zero and the
seven internal grid roots). The actual monomial
stage order-eight identities make its combined
tap at each numerical input label equal the
formal integral of that label's cardinal
polynomial on the eight-label grid through the
output's clock. Indeed that cardinal polynomial
has degree seven, hence can be tested directly;
there are no contributions from the blind
coordinates or the later terminal.

The replay checks all \(8\cdot7=56\) integrals
of cardinal **numerators** from zero to an internal
output, and every one is nonzero at \(103\).
The denominators are nonzero by distinctness,
so each numerical internal label supplies
an actual earlier physical predecessor of the
first nonorigin output. No other nonorigin
output-bearing row is earlier, including its own
diagonal. The earlier predecessor for each
internal label must therefore be its zero-output
physical copy. All seven such copies are before
that first output, which is at least stage nine.

## 3. Why the finite check transfers

The replay constructs the rational monic \(J_7\)
by the exact Rodrigues formula, verifies its
ordinary beta orthogonality and parity under
\(Y\mapsto1-Y\), and reduces it at \(103\).
Both the reflected and forward sets of internal
roots are thus the same fixed grid. At any
place over \(103\) its characteristic-zero
roots are integral, and their reductions are
distinct and avoid \(0,1\), by the checked
simple monic reduction. The exact polynomial
integrals use denominators at most sixteen.
An actual zero in either finite-root family
would remain a zero after reducing the
corresponding distinct roots. The full
geometric small-field lists exclude it.
No reduction of an original tableau or any
unverified row-tap denominator is required.

Run the standalone exact grid replay with
Python and python-flint:

    python3 replay.py
