# Guarded non-diagonal second row in the correlated −5/3 chart

This is a distinct exact real scalar-plus-four **prefix** at
the [exceptional four-copy old decoder](../dirk14-minus-five-thirds-correlated-restore/README.md).
The second reverse row is independently prescribed to be
non-diagonal. Its true separated third quadratic and its zero-self
fourth are certified on the same common real scalar box.
All fifteen scalar weights are live, and all forty original low
reads are literal. The
[regular fifth obstruction](../dirk14-correlated-regular-fifth-obstruction/README.md)
applies to this fixture. No full tableau or ordinary
order-fourteen bound is asserted.

## Literal second row and exact third quadratic

Let \(A,B,C\) be the first three reverse clocks. The first row
is diagonal \(A\) and \(h_A=A^2/2\). Prescribe
\[
                  h_B=\frac{21}{20}\frac{B^2}{2}.
\]
The second row's actual first tap and diagonal are
\[
                  q=\frac{h_B-B^2/2}{A-B},\qquad B-q .
\]
Thus \(q\ne0\) by construction. These first two rows
calibrate the true affine \(T_2,R_0\) from
\(A_*X^2=X^3/3+hT_2\) and \(A_*h=hR_0\).
Let \(H_1\in P_1\) interpolate the two earlier heights
and \(L_2=(X-A)(X-B)\). At a separated third, the actual
three scalar reads determine its row by Vandermonde.
Its self tap satisfies
\(d L_2=J L_2+h(T_2-A-B)\). The true h read is equivalent
to \(d(h-H_1)=(R_0-H_1')h-JH_1\), because the input
\(h-H_1\) vanishes on the first two columns. Thus the third
condition has the exact quadratic
\[
 (J L_2+h(T_2-A-B))(h-H_1)
                  -L_2((R_0-H_1')h-JH_1)=0.
\]
Every factor is evaluated at \(C\). The replay chooses
the minus radical with strictly positive discriminant.
The whole closed common box guards the leading coefficient
near \(0.2522048241591\), and discriminant near
\(0.0001253856795585\), on the selected simple branch.
The non-diagonal tap itself is strictly negative, about
\(-.0042482822414\).

## Same real scalar data, exact four rows

On the resulting three literal heights, let
\(H_2=\alpha X^2+\beta X+\gamma\) interpolate them, and
set \(V_0=R_0-\mathcal T H_2\) as in the regular theorem.
The actual \(B_0=\alpha(1/3-V_0')\) is strictly live,
about \(0.3999281449175\). The true separated fourth is
therefore taken at
\[
       D=\frac{2\beta\gamma}{\beta^2-8\alpha\gamma},
                 \qquad h_D=\frac{JH_2(D)}{V_0(D)} .
\]
All of the height and sign guards from the regular theorem
hold, including the three quadratic factors
\(\beta^2-8\alpha\gamma,\beta^2-6\alpha\gamma,
3\beta^2-16\alpha\gamma\).
By its actual fourth law, these are sufficient for the
scalar row through degree three, the two existing marked
reads, and the zero self tap. In particular the true
stage at \(D\) is not chosen by a numerical scalar fit.

Use the same old rational scale \(a=.089\), monic
density family \(S_w=S_0+wS_1\), and signed scalar slack
\(\kappa=10^{-35}\) as the
[previous moving construction](../dirk14-correlated-restore-constant-cofactor-four/README.md).
An actual late scalar contact obeys
\(S_w(X)=\kappa p(w)(X-d)h(X)\), with
\(p(w)=B_3(d)S_w(d)/\delta\).
Eliminate the affine \(w\) from this equation at \(D\).
Then solve its three remaining instances at \(A,B,C\).
The guarded root selection uses the actual radical and
the true fourth height throughout. Newton only chooses a
rational center. A fixed dyadic preconditioner gives
a scaled step below \(1.923\cdot10^{-146}\), and derivative
error below \(1.889\cdot10^{-107}\), on the full closed
sup-radius \(10^{-111}\) box. This is a contraction into
that box and proves all four height equations jointly.
The exact branch has \(w\) about \(-.0800697720\) and
\(D\) about \(-.0804251961\).

The scalar reconstruction is the same partial-fraction
construction as before, on this new joint branch.
Use the nine live reference weights on \(B_3 S_w\), interpolate
\(T_5\) at the six real density roots, and choose monic
\(P_6\) with the four prescribed values
\(-T_5(X)/(p(w)(X-d)h(X))\) at the actual contacts.
Two fixed real anchors \(10^{12},2\cdot10^{12}\) leave a
unique monic quartic interpolation for the other factor.
Its roots are real simple and strictly separated from the
density roots. With \(L=S_w P_6+\kappa T_5\), exact
substitution places all four contacts in \(L\).
The twelve disjoint root brackets and actual cofactor
guards certify all fifteen live weights and exact scalar,
linear, quadratic and correlated moments on this same data.

The first four physical rows are then reconstructed from
the true scalar reads with their respective chronological
donor widths. The third and fourth established marked
constraints follow from the exact causal equations above,
not from interpolation at a future row. Only remaining
unconstrained low ratios are calibrated on attained values
within their degrees. Independent interval replay checks
all forty true reads. A fifth live separated height is
impossible by the regular fifth determinant regardless
of how the residual scalar labels are ordered.

## Replay

With SymPy and python-flint, alongside the prior scalar-source
folders:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The executable imports the previous moving four-row scalar
source (and transitively its three-row source) for shared
exact primitives only. Its second and third rows, selected
root and all four scalar contacts are new.
