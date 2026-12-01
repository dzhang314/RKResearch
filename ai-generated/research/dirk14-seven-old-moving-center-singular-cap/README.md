# The undivided singular fourth branches of the moving double-center chart

Completes the complementary case of the
[regular moving-first-radius cap](../dirk14-seven-old-moving-center-regular-cap/README.md).
Keep exactly the same hypotheses, including the 7+13 late-origin
fold, both first-forward raw zero helpers, the same decoder and
restores, true \(D_0=0\), **local** \(D_1=(w_*/2)e_*\), and all
max-child-seven conditions through fourteen. The scalar chronology
remains one initial reflected pair, early center, six reflected
arms of a monic square-radius cubic, late center, and late origin.
All proper sites/cardinals are live and distinct apart from the
intended center repeat. This packet does not assume an even
center moment, any \(D_2,D_3\) tie, or fixed live mass splits.

## Use the original augmented fourth-contact minors

Let \(a\) be the first squared radius, \(r\ne0\) the first signed
arm, \(Q(Y)=Y^2+c_1Y+c_0\) and \(P=(Y-r^2)Q\). The true scalar and
fourth causal equations are \(I(A_s Q)=I(A_4 Q)=0\), with \(A_s,A_4\)
defined in the regular packet. If their two-by-two coefficient
determinant is zero, all three two-by-two minors of the **augmented**
two-by-three system must vanish. The replay forms those minors,
not only the dropped determinant.

Their exact lexicographic basis over \(\mathbb Q\) has a linear
equation for \(a=a(r)\) and a multiple of \(r^2 G(r)\), where
\[
  G(r)=43512r^7-89859r^6+22028r^5+52941r^4
          -22632r^3-11697r^2+5508r+231 .
\]
The zero arm is excluded by distinctness from the center. The
septic is irreducible; all its embeddings, including every
admissible real specialization, can be dealt with in the single
exact degree-seven algebra. Here \(I(A_s)\ne0\), a nonzero
field element so independent of the embedding. Thus \(c_1\)
is left entirely free and \(c_0\) is affine in it. Substitution
checks **both original fourth equations** as polynomial
identities.

## The degree-seven algebra preserves every rank branch

For this full affine quotient family, form the same four actual
supported-output conditions on the two pooled density coefficients:
\[
 \begin{bmatrix}
 M_{00}&0\\0&M_{02}\\M_{10}&M_{11}\\M_{11}&M_{12}
 \end{bmatrix}
 \begin{bmatrix}\lambda\\\beta\end{bmatrix}
 = \frac18\begin{bmatrix}\kappa_0\\0\\\kappa_1\\0\end{bmatrix}.
\]
It is enough to test \(h=N^\top d\); no \(D_2\) assumption is needed.
Neither a live coefficient pivot nor a presumed rank of this
four-by-two matrix enters the necessary augmented minors.

For each trace use its exact coefficient formulation over
\(\mathbb Q[r]/(G)\). The multiplication matrices modulo \(P\)
for \(\Theta\) and \(Y\Theta\) have live determinants on every
guarded specialization because the roots/cardinal numerators
are live. The center denominator \(P(0)\) is live as well.
Cramer's rule there produces the required numerators; multiply
each of the four rows by its live denominator and suppress the
common nonzero factor \(1/8\) by a change of unknown scale.

A consistent system requires that all four three-by-three
augmented minors vanish, even if the coefficient rank drops.
Their degrees in the free \(c_1\) are \(6,3,6,4\); their gcd is of
degree two and becomes a unit after removing **only factors of
the already-live denominators**. The direct exact gcd thus rules
out all guarded singular possibilities, without passing through
a specialized Cramer pivot for the original fourth contact.
Together with the regular cap this closes the entire symmetric
six-arm, double-center, local-\(D_1\) architecture described
here. Asymmetric arm sets, a diffuse \(D_1\), or different
causal banks are not addressed.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
