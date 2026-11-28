# A genuinely non-reflected factorial-paid old bank after releasing one tap

The
[previous classification](../dirk12-two-copy-old-prefix-classification/README.md)
keeps each mini row's original five donors. This subsequent
construction changes **one actual causal access** without
adding a row: the later mini row can read the earlier,
already-size-six-pure mini row. It gives a non-reflected,
factorial-paid ten-row old bank with the two genuine
size-seven copy ports and old residual rank three. It is
not yet a full width-18 DIRK12 tableau.

Keep the usual normalized clocks
\[
 (0,a/4,a/2,a,d,1,t,s,Z,U),\quad
 (a,d,t,s,Z,U)=(4/5,1/3,-3/5,1/5,-1,-2).
\]
The only added nonzero entry is the causal tap from old
row 7 to old row 6 (zero-based), with value
\(\eta=-13/14700\). Compensate its five earlier row-7
cardinal donors \(D=(0,a,d,1,s)\) by subtracting
\(\eta L_D(t)\), where \(L_D(t)\) is their actual point
evaluation row. This makes the complete perturbation
\[
 \eta(\boldsymbol e_6-\boldsymbol L_D(t)).
\]
It preserves all scalar powers of degree at most four.
It preserves the actual size-six rooted conditions at
the port: the new donor \(t\) is already size-six pure
and the earliest donors it compensates are
size-five pure, which is all their children use.

At size seven the actual change to the three mini
residual reads (missing degree-five primitive, column-3
tap, column-4 tap) is \(\eta\) times
\[
 (\prod_{v\in D}(t-v),\ -L_{D,a}(t),\ -L_{D,d}(t)).
\]
The determinant against the first two actual mini rows is
affine in \(\eta\); its nonzero coefficient is checked,
and its exact root is the displayed tap. In this chart
one need not impose the old \(t+s\) equation: the literal
extra tap pays that rank debit. Choose \(s\) by the
still-necessary penultimate five-node primitive identity;
here \(Z=-1\) is different from \(2,2t,2s\), so no mini
clock is its reflection center.

The literal raw common denominator is \(6985440000\),
with no prime factors outside \(2,3,5,7,11\).
The exact replay verifies all 85 old rooted vectors
through size seven, low purity of all six decoder ports,
size-seven purity of both old copy ports, a rank-three
actual residual polynomial space, and literal agreement
of the penultimate row with the integrated six-port
cardinal decoder, including the zero future tap.
There is no opaque rescaling or new stage cost.

In the optimal \(\mathbb F_{13}\) scalar census, this
same raw opening has actual positive mixed/merge checks
with physical copy labels \(z=5,u=10\): the later two
reverse unmerged labels are \(3,8\), first two \(7,11\)
(in either order within each pair), proper heads
\(4,6,9\). This is a local constructive checkpoint,
not a rational body or a factorial-only continuation.
The remaining work is to find a paid exact six-node body,
three signed reciprocal head coordinates, and the
literal reverse taps over the factorial localization.

Run \(\mathtt{python3\ -B\ construct.py}\) with the sibling
classification packet accessible. This packet has an
exact arithmetic replay, not a fresh native Lean theorem.

### Checked mixed completion in characteristic thirteen

The exact local tableau is in [released-F13.json](released-F13.json).
Over the prime field, the physical scaling is 8 and the first two
diagonal entries are 0 and 6. Regenerate the literal with
`python3 -B verify-released-F13.py /tmp/released-F13.json`; the script
recomputes the original size-seven flags, checks and applies both literal
merges, and verifies all 7,813 order conditions. The independent
rooted-tree replay is `python3 -B verify-released-independent.py released-F13.json`;
it also verifies the normalized size-13 bush failure. This verifies exact
order twelve in characteristic 13, not a new characteristic-zero continuation.
