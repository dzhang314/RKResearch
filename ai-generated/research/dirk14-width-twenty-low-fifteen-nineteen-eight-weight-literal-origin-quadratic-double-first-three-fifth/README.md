# A fifth proper debut cannot coalesce with one of the first three

In the same normalized real width-twenty DIRK14 chart and
double-root residue at nineteen as the
[fourth/fifth collision proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-fourth-fifth/README.md),
suppose the two distinct actual lifts of the repeated residue
root occur at the fifth proper debut \(e\) and at one of the
first three, denoted by \(s\). This case is impossible.
The result covers an early-dead head, all fourth valuations
for three live heads, and either completion alternative,
including both physical types of a completed pair.
No Galois group assumption is needed. This does not address
two early lifts or an early lift coalescing with the fourth
debut, nor any other stage window.

## 1. Moving the difference row to the matched first label

Set \(\varepsilon=e-s\) and
\(\xi=(h_e-h_s)/\varepsilon\) in characteristic zero.
The first three and fourth labels are still distinct in
residue, all nonzero, so the fourth calibration, projective
singular line and pole pivots of the parent proof are
unchanged. The first-five scalar and marked determinants
now subtract the proper row at \(s\) from the row at \(e\)
before dividing by \(\varepsilon\). With its negative
mark derivative at \(s\), the interpolation formula
for \(p_h\) is exactly the parent formula replacing
\(d,H\) by \(s,h_s\) **in the difference at the matched
label**, not in the fourth equations. In particular the
derivative cardinal is \(G/G'(s)\) on the first four
labels and zero, with unit denominator. The confluent
head-and-\(v\) row is
\[
            (\xi,\ s\xi+h_s,\ s^2\xi+2s h_s,\ v'(s)).
\tag{1}
\]
The scalar primitive derivatives are zero; the mark
primitive derivatives are \(-h_s\) and \(-s h_s\).
The first-four cofactor of the actual fifth tap is unchanged.

Write \(w(x)\) for the scalar discrepancy multiplier of
\(\Xi\) and \(y(x)\) for the affine marked correction
in \(\mathcal Jm(e)+h_e y(e)\). Respectively these are
\(1-F(x-d),\,Y(x-d)\) in the regular \(L=1\) chart,
and \(x-k,\,Y_*\) with the singular/pole fourth pivot.
The genuine first-three Hermite conditions give
\[
  \Xi(s)=0,\quad \mathcal J\Xi(s)=h_s w(s),\quad
  m(s)=-h_s,\quad \mathcal Jm(s)=-h_s y(s).
\tag{2}
\]
The no-completion fifth diagonal eliminant therefore
divides exactly by \(\varepsilon^2\) after
\(h_e=h_s+\varepsilon\xi\). Its reduced polynomial is
\[
  (-h_s w'(s)-\xi w(s))(m'(s)+\xi)
    -\Xi'(s)\bigl(-h_s+h_s y'(s)+\xi y(s)\bigr).
\tag{3}
\]
This formula does not require \(w(s)\) to be a unit.
In particular we test the pole of \(\xi\) even with
no completion, rather than invoking the regular
\(4/5\) monicity assertion.

For a completion use the parent cleared pair parameters
\((f,g)=(F,dF+1)\) in the regular chart or
\((f,g)=(1,k)\) in the other charts.
The genuine grade-eight rank-three minors with both
\(s,e\) use the derivative row whose first two entries are
\(f h_s+(fs-g)\xi\) and
\(s[f h_s+(fs-g)\xi]+(fs-g)h_s\).
The other entries are \(v'(s),0\).
When the ordinary first-four minor is used no row is
differenced. The completed-pair appended diagonal rows
are unchanged; apply them to the first four with the
interpolated marks above. The feedback equation divides
by \(\varepsilon^2\) as before: \(\Xi(e)\) contributes
one power from (2), \(D_0\) one power from (1), and
the eliminated diagonal expression two. This includes
a pair completing at the matched earlier label's clock,
without dividing by \(fs-g\).

For finite \(\xi\) we use both scalar lines in the
homogeneous eliminants. For a pole of \(\xi\) we use
the highest coefficients of the exact integral equations
at their prescribed degrees, including the unchanged
rank condition where applicable. No claim about the
valuation of any actual fifth diagonal is needed.

## 2. Early-dead orientations

The initial live heads \(1,z\) and dead head \(0\)
give the same cubic, unit \(N\) check, \(D H=zN\),
and actual \(z\ne0\) as in the parent proof.
Scale both fourth and fifth scalar rows by \(D\).
From that fifth row subtract \(D\) times the original
row at \(s\) and divide by \(\varepsilon\).
Its exact head is
\[
       D\xi\,\mathbf g(e)+D h_s
                  \frac{\mathbf g(e)-\mathbf g(s)}{\varepsilon},
       \qquad \mathbf g(x)=(1,x,x^2).
\tag{4}
\]
The scalar tails are likewise exact polynomial divided
differences times \(D\). The coefficient of \(\xi\) is
again divisible by \(Dz\). In the term independent
of \(\xi\), the head contribution of (4) carries \(z\)
unless \(h_s=1\). Thus the other determinant term
carries \(z\) in the \(h_s=1\) case and \(z^2\) in
the \(h_s=z\) or \(h_s=0\) cases, by the same count
of three head columns. Eliminate \(\xi\), cancel
\(Dz^2\) or \(Dz^3\) respectively as an exact polynomial
factor, and only then reduce. The first scalar identity
and \(N\) being a unit ensure that \(D\ne0\) in
characteristic zero; neither \(D\) nor \(z\) is divided
out of its residue. The cancelled scalar polynomial
is coprime to the fourth cubic in all oriented roles.
This branch again needs no marked fifth equation
or assumption about a preceding completion.

## 3. Replay and census

The repeated residue is fixed at the matched role.
Choose the other two first-three labels from the five
simple roots and the fourth from the three remaining
simple roots. Thus there are 30 all-live regular
planes, 60 singular points and 30 fourth-pole points.
For a dead head, all six orientations of each initial
triple are checked, giving 180 cases.
The proper residue roots are already in
\(\mathbb F_{19^{12}}\). The singular fourth quadratic
may have degree-two factors there, so the computation
is made in \(\mathbb F_{19^{24}}\); both singular
roots are checked with their full multiplicities
and no collapse of the actual simple-role differences.
The wrapper applies a checksum-verified patch to the
parent engine and independently replays its two modes.
This is an exact written local case, not a Lean-native
or unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
