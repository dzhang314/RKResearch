# Seven literal reverse rows with a live raw zero-weight donor and origin birth

This is a separate positive local architecture, not a continuation through the blocked nonmonomial first-five pole. It has one physical zero-weight fifth with an independent nonzero raw \(h\) component, and a later live copy of the numerical origin where a new nonmonomial height first appears. All seventy local weighted scalar/marked read identities hold. The scalar quadrature and later rows are not yet constructed.

## Why the new height must be born at an origin

Start from the linear exception in the [primitive dispatch](../dirk14-diffuse-d2-direct-signed-zero-fifth-primitive-dispatch/README.md), with actual earlier \(g=\gamma Y\) on weighted support. At that calibration the original marked target ratios are
$$
 H=Y/2+\gamma P(Y),\qquad S=Y^2/3+\gamma P(Y^2)
$$
as polynomials: the proper known rows determine them within their respective affine and quadratic degree bounds. Suppose the same actual scalar reads on \(Y,Y^2\) and marked reads on \(g,Yg\) persist. Take the first later live row with a nonmonomial height, put \(\Delta=g-\gamma Y\) there, and subtract \(\gamma\) times those two scalar actions from the marked actions. All earlier effective differences vanish, including at any earlier zero weight. Its literal self \(d\) must satisfy
$$
 d\Delta=(Y/2)\Delta,\qquad dY\Delta=(Y^2/3)\Delta.
$$
At live \(\Delta\) this forces \(Y=0\) and \(d=0\). A first live departure at a new nonzero clock is impossible under the retained laws. This is a necessary low-read fact, not an assertion that a repeated origin automatically works.

## A real rational raw realization

The first four normalized clocks are \(0,1,2/3,3/4\), the zero-self fifth is \(v=29/48\), and the sixth is at \(-4v=-29/12\) with self \(-v\) and zero effective fifth tap. Their finite model heights are \(Y/6\). The actual seventh is another numerical \(0\), with height \(1/7\) and self zero. Its five living previous scalar donors have distinct numerical clocks, and solve the actual scalar reads from degree zero through four. It does not use the zero-weight fifth for those reads. Its marked outputs on the three inputs \(g, Yg,Y^2g\) follow from the true earlier linear height and the corresponding lower scalar reads.

Let \(L\) be the monic hull of the five proper old labels. Fit the actual degree-four fifth scalar ratio \(P_5\) on those five earlier positions in the finite lower model. The degree-four numerator that preserves its old values is
$$
 P_{5,\mathrm{num}}=(1+sY)P_5-s[Y^4]P_5\,L.
$$
The actual seventh's scalar-five action at \(0\) uniquely fixes \(s\) using the live product \([Y^4]P_5\,L(0)\). Here it gives \(s=-48/29\) exactly. Thus the affine cofactor \(\lambda=1+sY\) is zero precisely at the physical dead fifth. The scalar-six numerator is similarly calibrated, of degree at most five, on the five proper labels and the new marked origin. This is a calibration of that local scalar output, not a fitted high-order projection or later-step condition.

For the raw weighted formulation retain individual \(w_5=0\); let \(G_j=w_jg_j\) and use \(G_j=\lambda(Y_j)\mathsf H_j\). At all live cofactor values take \(\mathsf H_j=G_j/\lambda(Y_j)\). At the dead fifth assign \(\mathsf H_5=2/11\) **without division**. The two origins have \(\mathsf H_1=0\) and a live \(\mathsf H_7\); both their individual scalar shares are live. At the dead fifth, every retained scalar and marked numerator vanishes, hence all the required raw weighted outputs there are zero even with \(\mathsf H_5\ne0\).

The script reconstructs the seven literal lower rows directly with the signed observation weights and a nonzero physical scale, dividing only by live weights. The two later entries into the dead fifth are genuine raw nonzero taps. Removing either one changes the actual raw \(\mathsf H\) action there by its coefficient times \(\mathsf H_5\), while all retained scalar and marked inputs at that donor are zero. Those two high controls have not been fitted. This exact example pays all seventy original weighted comparisons, seven scalar and three marked at each physical row. The model weights are not an actual complete signed scalar quadrature, and no order or stage-count bound is claimed.

Use Python and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
