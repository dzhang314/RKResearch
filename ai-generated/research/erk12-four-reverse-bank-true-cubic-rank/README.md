# A genuine rank-three four-row reverse bank must have a literal truthful last clock

Take a strict real four-row reverse bank with distinct original
clocks \(0,\alpha,\beta,r\), all but the origin nonzero. Let \(L\)
be its actual primitive matrix, let \(C=\operatorname{diag}(c)\),
and assume the actual frame \(1,c,c^2,e\), with
\(e=Lc-c^2/2\), is invertible. This defines the unique quadratic
decoder \(D\) sending those four columns to \(1,Y,Y^2,0\).
Let \(V_3\) be the span of the actual length-three discrepancies
between the nominal polynomial and the decoder of the original
word in \(L,C\) applied to \(1\). The low decoder is exact
through length two by definition. Write \(B_4=V_3+YV_3\).

Then \(\dim B_4\ge3\), and equality holds exactly when the
**literal fourth row** reads all ordinary length-three words
truthfully at its own clock \(r\). In that case
\(V_3=Y(Y-r)\mathcal P_1\), \(B_4=Y(Y-r)\mathcal P_2\).
A genuinely off-mesh common zero, or a double origin,
cannot replace that physical last row. This is a decoder
classification under distinctness and real frame assumptions,
not a lower bound on ERK12 and not a repeated-clock classification.

## True span and possible common roots

All discrepancies vanish at the origin, since \(D(0)\) is
evaluation on the actual origin row. The pure clock cube
has monic cubic discrepancy. The original word combination
\(Ce=C Lc-C^3 1/2\) and the combination
\(Le=L^2c-Lc^2/2\) are nominally zero. If \(V_3\) were only
the cubic line, both quadratic decodes would therefore be
zero. Then \(Ce\) and \(Le\) are multiples of \(e\). Since
\(e_2=-\alpha^2/2\ne0\), distinctness of the clocks forces
\(e\) to be supported at the second row. The second component
of \(Le\) is zero, so \(Le=0\); its third component gives
\(L_{32}=0\). But then \(e_3=-\beta^2/2\ne0\), contradiction.

Thus \(\dim V_3\ge2\). Multiplying the monic cubic by \(Y\)
adds at least one degree. If \(\dim B_4=3\), then
\(\dim V_3=2\) and there is nonzero \(f\) with \(f,Yf\in V_3\).
This \(f\) has degree exactly two: degree at most one would
make \(\operatorname{span}\{f,Yf\}\) unable to contain the
monic cubic. The origin zero makes the rescaled \(f\) equal
to \(Y(Y-v)\); in particular \(V_3=f\mathcal P_1\).

If \(v\ne0\) is not an old clock, the putative genuine
point read \(b=D(v)\) is exact on \(1,c,c^2,c^3\). The
last equality follows from vanishing of the actual monic
cubic discrepancy at \(v\). Therefore \(b\) is the unique
four-node Lagrange read, and its three nonorigin coefficients
are nonzero. The two rows \(b,bC\) act independently on the
three-dimensional origin-zero subspace. They annihilate
\(e\) by the decoder and the actual nominal-zero word \(Ce\).
They also annihilate \(c(c-v)\) by moments of degrees one
through three. Their common kernel is one-dimensional, so
\(e\) would be a multiple of \(c(c-v)\), contradicting the frame.

If \(v=0\), the common double zero says the derivative
functional \(D'(0)\) is truthful on \(1,c,c^2,c^3\) and
kills \(e,Ce\). It is the derivative at origin of the
four-node Lagrange read. Each nonorigin Lagrange polynomial
has a simple root at 0, so all three derivative coefficients
are nonzero. The same two independent restrictions now kill
\(c^2\), putting \(e\) on that line and again contradicting
the frame.

Otherwise \(v\) is a literal nonorigin clock. Evaluation
on all pure powers through degree three makes \(D(v)\)
exactly that row's coordinate functional. At the second
row the quadratic defect is nonzero. At the third row
truth of \(Lc\) needs \(L_{32}\alpha=\beta^2/2\ne0\)
and then \(Le\) is nonzero there. So \(v=r\) is the fourth
clock. Conversely a genuine truthful fourth row annihilates
each actual length-three discrepancy along with the origin;
the proven lower dimension then makes \(V_3=Y(Y-r)\mathcal P_1\).
The added clock prefix gives exactly dimension three.

The real truthful row can be implemented by the literal
taps reproduced in [the Radau fixture](../erk12-twenty-f9-r4-radau-eleven/README.md).
The classification leaves repeated clocks and noninvertible
quadratic frames open.

## Replay

Run python3 -B verify.py and sha256sum -c MANIFEST.sha256.
The symbolic replay checks the Lagrange evaluation and
derivative identities, determinant guards, and true
chronological third/fourth-row relations. It uses SymPy.
