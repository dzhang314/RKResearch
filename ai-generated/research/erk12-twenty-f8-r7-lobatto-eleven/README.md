# Exact ordinary order eleven in 20 stages via a physically rough seventh reverse row

This uses one guarded real fibre of the [rough-seventh first-gate construction](../erk12-twenty-f8-r7-lobatto-rough-ingress/README.md). It uses the new \(F_8/R_7/S_7-2\) stage split: nine verified literal identifications of 29 raw rows leave exactly 20 strict stages. All 3,047 ordinary rooted conditions through eleven hold exactly and one original size-twelve tree fails. This improves neither the ordinary order-eleven nor the real order-twelve stage bound.

## Exact literal sample and order

The sample uses the zero-based Lobatto indices
\((a,r,u,\ell)=(1,2,4,3)\), where index 3 is \(1/2\).
It solves the rank-seven affine system exactly, checks the new
row really does fail a cubic word value, and independently
replays the actual seven-row bank. Choose \(J\) proportional
to the nonzero cubic direction of the old fourth plane, with
the required \(I_\ell J=1/\tau\). The new fourth space has
rank one, with generator \(f\) satisfying \(I_\ell f=0\) and
\(f(\ell)\ne0\). All later scalar receivers pay this genuine
direction by the single earlier observation at \(\ell\), with
tap \(I_yf/f(\ell)\) at interior \(y\). The scalar endpoints
remain nontransmitting; the reverse origin is the zero row.
The emitter also pays the rank-one primitive at the final
reverse endpoint \(y=1\) in this sample. That optional
incoming endpoint tap does not change its outgoing column
or its physical forward merge.

The forward head is the independently checked rational
[Owren–Zennaro prefix](../erk-continuous-five-eight/README.md).
The generator verifies all normalized outgoing column
equalities for the seven signed copies, performs the actual
weighted transpose, verifies the endpoint and signed
identifications, and counts **20 strict physical rows**.
The exact literal digest is
149bef265096625c7277e826db1932b8e335398a7527527ee99edf3c1523b92c.

The original Lobatto radical representation is a real field.
Let \(G=\sqrt{15}\),
\(H=\sqrt{495-66G}\), \(J_+=\sqrt{495+66G}\), all positive.
Both radicands of \(H,J_+\) have rational norm
\(33^2\cdot165\), which is not a rational square. Their product
\(33^2\cdot165\) is not a square in \(\mathbb Q(G)\), since
neither \(165\) nor \(165/15=11\) is a rational square.
Thus the three successive quadratic adjunctions give degree
eight; the positive roots also show \(0<H<J_+<33\).
The exact algebra computations therefore carry to the real
Lobatto orientation. The rooted auditor independently changes
to the power basis of \(G+H+J_+\) and checks all 64 tower-basis
products against polynomial quotient multiplication.

An independent leaf-graft census then evaluates the literal
tableau in that exact field: all 3,047 rooted conditions
through eleven pass. The first failing size-twelve tree in
the displayed sort is the root with five leaves and the
size-six bush as its sixth child. Its residual has degree
seven in the verified power-basis field and is exactly
nonzero.

## Reproduction

Requires Python and python-flint, the pinned [forward literal](../erk-continuous-five-eight/prefix.json) (public commit eefac5a6), and the sibling [first-gate constructor](../erk12-twenty-f8-r7-lobatto-rough-ingress/ingress.py).

    sha256sum -c MANIFEST.sha256
    python3 -B literal11.py
