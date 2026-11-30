# Projected high ninth obstruction for the certified constant-cofactor fixture

This tests the **actual high ninth** of the
[certified constant-cofactor eight-row prefix](../dirk14-null-restore-constant-eight/README.md).
All three possible ninth positions have correct literal
nine-read low rows. Every such row fails all three projected
high reads strictly. This closes that certified scalar/early
fixture under the stated continuing nine low laws, not the
whole moving family or the real width-twenty problem.

## The high debts follow from actual order fourteen

Keep the actual restored [two-copy old fold](../dirk14-eight-old-null-restore/README.md)
and the constant-cofactor normalized low laws on all candidate
reverse rows: the six scalar primitive outputs through power
five, the true \(Ag=g/2+h\), \(Ah=hQ_0\), and \(A(Yh)=hR\).
Use a raw \(H\) obtained by weighting the actual \(h\) values.
\(G\) is the true local difference at the proper repeat.
The displayed argument is invariant under nonzero normalization
scales, so common powers of \(\eta\) are omitted.

Ordinary order fourteen directly gives \(D_6\perp Z_7\).
In this branch the two other necessary high moments are
\[
                  N^T(Y^2H),\ N^T(Y^3H)\ \perp Z_7 .
\]
For the first, test the true \(D_3=(3/2)G+\lambda H\),
\(\lambda\ne0\), on the actual residual of \(Y^2Av\)
for any grade-seven \(v\). This input is a combination of
rooted inputs through size ten. Its residual differs from
\(Y^2 N Z(v)\) by \(B_2P_6\): the true unary difference is
\(B_2P_4\) and the scalar-clock differences follow by the
two literal copy evaluations. The polynomial part is killed
separately by \(D_3\). Also \(Y^2G=G\) and \(N^TG\) already
kills \(Z_7\) by the actual \(g\) law and \(Z_7\subset B_2P_4\).
This proves the first high moment. Next test the actual
\(D_5=2G+H C(Y)\) on the residual of \(Av\) (grade at most
eight). Its additional \(B_2P_4\) is killed by \(D_5\), since
the constant cofactor makes \(H\) kill \(B_2P_8\).
The powers below the live cubic coefficient of \(C\) are
already paid by the two low marks and the first high moment.
The cubic therefore gives the third high moment. None of
the three is an output one can retarget arbitrarily at ninth.

## Three rational projected tests and one common numerator correction

Let \(\Phi=(X-1)(X-2/3)(X-1/3)\) and
\(\xi=3X-2\). The old checked projected band
\(U'=Z_7\cap\{p:p(1/3)=0\}\) has dimension three.
It is exactly the subspace of \(\Phi P_3\) whose two
physical primitive feet at old unit clocks 1 and 2 have
ratio 1 to 2: the two derivative directions have zero
feet and the third has that live ratio. In the centered
coordinate this is equality of the two integrals over
\([-1,0]\) and \([0,1]\). Since \(\Phi\) is odd there,
a basis is
\[
       \Phi\,\xi,\qquad \Phi\,\xi^3,\qquad
       \Phi\,(1-3\xi^2).
\]
Indeed the two odd multipliers give even integrands,
and the last is the unique even-multiplier direction
integrating its odd integrand to zero on \([0,1]\).

The full \(U\) may differ in its extra unprojected direction,
but \(U'\) never sees the fixed last reverse position \(1/3\).
On each high output, normalize by the actual \(h\) value
on proper labels, removing \((15/7)g\) in the scalar sixth
defect. At the first \(1\) that removes its actual
trapezoidal defect, and both marked high outputs are zero
there since all its \(h\)-inputs are zero. Pooling the
pair thus uses the actual normalized high ratio from the
second \(1\) alone. The first origin contributes zero.

In each projected moment, the raw constant cofactor
cancels \(B_2\), and the additional factor \(X-1/3\)
cancels the omitted site from the cardinal derivative.
Consequently it is precisely
\[
            \sum_{i=1}^9
                 \frac{Q(\xi_i)\,\rho_i}{L_9'(\xi_i)}=0,
      \qquad Q\in\{\xi,\xi^3,1-3\xi^2\},
\]
where \(L_9\) is the hull of the nine non-last proper
labels in centered units and \(\rho\) is the high ratio.
Six ratios are already known from actual physical rows.

Let \(E_6\) be the six-known-label hull and let \(P\in P_5\)
interpolate those known high ratios. If the three unknown
centered labels have hull \(L_3=\xi^3-s_1\xi^2+s_2\xi-s_3\),
the exact projected target is the evaluation of
\[
       P+[\,\xi^5\,]P\ E_6 R_2,\qquad
       R_2=-\frac{3\xi^2-3s_1\xi+3s_2+1}{s_1+3s_3}.
\]
This is a single common shape correction for **all three**
high outputs; it is not another free high parameter.
To verify, only the \(\xi^3\) test detects \(P\), by the
leading-cardinal coefficient on nine sites. The \(E_6\)
factor in the correction removes the six earlier sites
and their hull factor from the three remaining sums.
On \(L_3\) the three tests of \(R_2\) are \(0,-1,0\):
they are the coefficients of \(\xi^2\) in the three
remainders. This is replayed symbolically.
The receiver evaluation determinant is the Vandermonde
times \(s_1+3s_3\) up to orientation, also checked exactly.
It is live at the current scalar fixture.
An unprojected old direction or a correction in the last
part of the chronology cannot alter those three forced
ratios on the non-last labels.

## Actual low square and strict high differences

The prescribed first forward clock \(1/3\) is the last
reverse row, so the three other unused fillers are the
three legal choices for ninth. In each case the six
scalar columns, \(g,h,Yh\) give a live nine-by-nine
matrix on the actual nine physical donor positions.
It chooses one causal row exactly, with no free self
or split once those nine low outputs are paid.

The replay tightens only the dependent scalar and filler
boxes inside those of the already certified real branch.
It verifies all nine low outputs for every legal next
label. It then compares its actual \(Y^6,Y^2h,Y^3h\)
outputs against the three uniquely forced projected high
targets. All nine differences are strictly nonzero
over the same real box (three differences at each of
three choices). Thus the current fixed eighth cannot
continue with any ninth under this global low flag.
Moving the actual earlier controls would change both
the known interpolants and the single shape correction;
no incompatibility for every such move is asserted.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
