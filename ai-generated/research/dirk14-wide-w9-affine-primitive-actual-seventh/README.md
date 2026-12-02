# A genuine affine-primitive, nonquartic seven-row prefix

This is a new positive exact seven-row shape on the
[affine adjusted primitive branch](../dirk14-wide-w9-affine-primitive-seventh-gate/README.md).
The actual physical \(Q=Ah/h\) retains a nonzero quadratic
coefficient. There are 70 **literal original comparisons** in
each of two true chronologies, and there is **no scalar attachment,
returning eighth, or width bound** in this packet.

Use shape first proper labels \(1,\,2/5\), and normalize the first
height to \(1\). The scalar first-two ratio required by the
actual local-\(g\) contraction is
\(h_{2/5}/h_1=(2/5)^3(2-2/5)/(2(2/5)-1)=-64/125\).
Choose a monic quartic \(p(Y)=Y^4+\beta Y^3+p_2Y^2+p_1Y\),
where its values at those two labels fix \(p_1,p_2\).
Take \(\beta\) to be the smallest real root of the exact cubic
\[
                  1025\beta^3-2380\beta^2-48496\beta+56448=0 .
\]
The polynomial is irreducible, with that root isolated in
\((-6.406,-6.405)\). The affine \(V\) fitting \(Jp/p\) at
the two earlier proper labels has exact slope \(-71/100\).
This makes the constant \(B_0=91/100\), live without any
exceptional monomial branch.

Define the actual monic earlier hull by exact division,
\(M=(Jp-pV)/B_0\). It contains \(0,1,2/5\); its other
two roots \(z,v\) are distinct real roots of the remaining
quadratic, in \((2.1916,2.1918)\) and \((3.8732,3.8734)\)
respectively. It follows by construction that the actual
first primitive mark is compatible at all four proper
labels. Compute \(W,V_2\) by their original marked ratios
at those labels, using inverse remainder of \(p/Y\) modulo
\(M/Y\). The inverse is exact; the origin is not used as a
proper sample. With \(r_2=\operatorname{rem}_M(Y^2p)\),
the two primitive polynomial divisions from the branch
theorem are therefore literal.

The first contact polynomial \(\Theta_1/Y\) actually drops
to degree one; no leading quadratic coefficient is divided.
The second has degree two, and their exact monic gcd in
the cubic field is \(Y-w\) with \(w\in(6.3026,6.3027)\).
Choose the actual fifth proper height \(Jp(w)/V(w)\).
All primitive and chronological guards are checked.
Its nonquartic coefficient in shape coordinates is
\(e_0=B_0/V(w)\in(-.2376,-.2374)\), and the actual
scalar hull identity \(JM(w)+h_w\mathcal L M(w)=0\)
is checked separately in the same exact cubic field.

For the literal reverse chronology, keep the original zero
and physical first trapezoid at \(1\), scale the five proper
labels by \(1/2\), and calibrate all heights by the actual
first-proper height formula. The two entries \(z,v\) can be
ordered either way; their weights and all causal rows are
rebuilt in the chosen order. The live original scalar-plus-\(g\)
systems through \(P_5\) pay the first six ordinary scalar
reads. By the exact primitive argument in the predecessor
the two marked contact polynomials imply the three true
marks and the actual zero self at the last row.
The replay additionally encloses all original marked and
scalar comparisons on the literal physical columns,
checks the live degree-two physical \(Q\) and the affine
adjusted \(V\), and requires all true numerical gaps greater
than \(.095\). This is not a cotemporal-limit or
borrowed-weight row.

## Replay

SymPy exact rational/cubic arithmetic and python-flint
outward enclosures. The original frame manifest is pinned;
the affine adjusted branch theorem is public `873680b1`.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 -B replay.py | diff -u expected.txt -
