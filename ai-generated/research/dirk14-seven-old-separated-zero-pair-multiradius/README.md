# Certified common three-radius scalar kernel, without a physical tableau claim

Keep the genuine separated pair and the same ordinary
reflection roles as in the
[second-radius scalar geometry](../dirk14-seven-old-separated-zero-pair-second-radius/README.md).
Vary three independent squared radii \(a,b,c_0\);
the final squared radius \(\delta\) and the co-site
label \(U_*\) are derived from the actual uniform
scalar hull moment and the true six-tail chronology:
\[
  \delta=\mathcal I(YF_0)/\mathcal I(F_0),\quad
  U_*=-m\mathcal I(F)/\mathcal I(FJ_0),
\]
where \(F_0=Y(Y-1)(Y-a)(Y-b)(Y-c_0)\),
\(F=(Y-b)(Y-c_0)(Y-\delta)\),
\(m=2(3-7a)/105\), and
\(J_0=-(Y-1)^2(2Y+1-3a)/12\).
All original proper sites, weights and the analytic
denominators remain guarded in the reported cube.

Let \(\mathcal F=(\mathcal F_0,\mathcal F_1)\) be the
two actual seven-output chronology functionals of
the [cofactor proof](../dirk14-seven-old-separated-zero-pair-radius-cofactor/README.md)
and put \(L_j=\mathcal F(U^j)\) for \(0\le j\le3\).
The degree-at-most-two common kernel is given by
the coefficients
\[
        (k_0,k_1,k_2)=
        (\det(L_1,L_2),-\det(L_0,L_2),\det(L_0,L_1)).
\]
With \(R=k_0+k_1 U+k_2 U^2\), the full three scalar
equations are
\[
  \mathcal F(UR)=0,\qquad
  E k_1+O(k_0+\delta k_2)=0,\qquad
  E=U_*(1-3\delta)+2\delta^2,\quad O=1+(2U_*-3)\delta .
\]
Here the first vector equality consists of two genuine
additional one-leaf reads. The last equality is the
actual last-two quadratic-contact condition once \(R\)
is normalized at the last ordinary column. The
reflection-normalized contact derivation is in the
second-radius packet; it is valid with the three radii
independent. The nonzero kernel component and the
nonzero actual normalization at the last and paired
labels are independently guarded.

There is a unique real common zero in the certified
rational-centred cube of radius \(10^{-30}\).
Displayed squared radii are
\[
      (a,b,c_0)\simeq
       (0.291395349976892132,\ 0.129191428001047162,\
        0.387366156171251998).
\]
The derived displays are
\(\delta\simeq0.785790749990358569\) and
\(U_*\simeq0.751579319138389044\). These decimals
are not the certificate.

## Outward replay

The source starts from three rational seed values,
takes five midpoint Newton steps (all centres stay
rational), and then premises no numerical existence
inference. Arb balls at 320 bits enclose the Jacobian
over the whole exact cube using forward first
derivatives. With the fixed rational preconditioner
\(Y\), it proves \(Y\) invertible, the centre shift
\(\|YF(x_0)\|_\infty<r/4\) and
\(\|I-Y\,DF(x)\|_\infty<1/4\) on the cube.
Thus \(x\mapsto x-YF(x)\) is a contraction and maps
the complete closed cube into itself. Its unique fixed
point solves all three scalar equations.

The same interval bounds check that the six squared-site
cardinal masses have magnitude greater than \(1/50\).
For a reflected pair, each individual physical weight is
half its squared-site mass, so its magnitude exceeds
\(1/100\). They also check squared-site gaps greater than \(1/40\) versus each
other and the relevant old/helper obstructions,
proper clocks, nonzero \(P_2\) minor, and nonzero
true last/pooled cofactor values. Division uses only
certified live poles.

This pays three original **necessary scalar tests**.
It does not certify actual \(N\), the full high
adjoint actions or any rooted order for a new tableau.

## Replay

Only new executable predecessor: the second-radius
contact packet (patch SHA-256
a31effea944659ccf9a7d68cdbaf178f4c59cf7a0bb3b47afe10572475aad985),
where earlier executable pins are listed.
Requires Python 3 and python-flint (Arb).

    sha256sum -c SHA256SUMS
    python3 -B root_box.py | diff -u expected.txt -
