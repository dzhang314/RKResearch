# Six physical reverse rows with the two top reciprocal controls

Use the
[five-row positive-Boole paired construction](../dirk14-boole-quadratic-alias-paired-five/README.md),
keeping its four proper chronological contacts, exact missing
clock, true heights and literal rows. This packet changes the
other retained scalar sites and attaches the **fifth proper
reverse row**, with nonzero self. It retains real scalar
precision thirteen and keeps all fifteen scalar weights live.

The added true low reads are **not** a free polynomial fit:
only the two independently permitted top-grade reciprocal
directions are used. It pays 54 actual scalar/marked reads on
the six rows, plus six auxiliary quartic marked calibrations.
The high dual spaces of a completed method, further physical
rows, and a real DIRK14 upper bound are not proved.

## 1. Exact sixth-row compatibility

Use \(X\) as before, with \(U=1+X^2\) and nonzero constant
paired cofactor \(\kappa=10^{-20}\).
If the intended full grade-eight space with proper numerators
\(U P_3+\mathbb R\kappa\) is attained, its spare residue modulo
\(U\) is a constant line. The first clock pad of that line is
not in the line. Thus lower components that still allow a
clock pad must have numerator divisible by \(U\);
the low scalar \(T_2,T_3,T_4\) and marked \(R_0,R_1\)
have the same polynomial architecture as before. Only the
two top coordinates \(T_5,R_2\) in these read families can have
independent additions of \(1/U\) to a cubic. The positive
prefix below simply tests that specific class of actual reads;
it does not assert that any actual \(W_8\) has been generated.

Denote the previous proper sites by \(A,B,C,D\), and let
\(H\in P_4\) interpolate the previous five heights, including
the zero origin. Let \(M=X(X-A)(X-B)(X-C)(X-D)\).
Write \(e=[X^4]H\); it equals the fourth-row increment
\(B_0/V_0(D)\) in the preceding packet, hence is live. Use
previous calibrated \(R_0,R_1\), and take the ordinary cubic
interpolants \(T_5^0,R_2^0\) on the four proper sites. Put
\[
       V=1/U-I_{A,B,C,D}(1/U),\qquad
       T_5=T_5^0+\alpha V,\qquad R_2=R_2^0+\beta V.
\]
The two controls leave all earlier scalar and marked reads
unchanged, including the zero origin where they are multiplied
by height zero. Define \(\mathcal T_0(X^j)=T_j^0\), using the
unchanged scalar laws for \(j<5\). For a new \(x\) and
height \(h\) write
\[
\begin{split}
 E&=h-H(x),& d_0&=(JM(x)+h\,\mathcal T_0 M(x))/M(x),\
 V_0&=R_0-\mathcal T_0 H,& U_0&=R_1-\mathcal T_0(XH)-X V_0,\
 W&=-J^2H .
\end{split}
\]
The six scalar powers determine the candidate physical row on
the five donors and self. Its diagonal is
\(d=d_0+\alpha h V/M\) because \(M\) is monic of degree five.
The first two marked reads are equivalent to
\[
\begin{aligned}
 hV_0-JH-d_0 E&=\alpha h V E/M,\
 h U_0-W&=\alpha h e V.
\end{aligned}
\]
The second expression comes from reading \((X-x)h\),
which equals \((X-x)H\) on the original inputs, and from
\(J(XH)-XJH=-J^2H\). Consequently the exact eliminated gate
is
\[
     eM(hV_0-JH)-E\{e(JM+h\mathcal T_0 M)+h U_0-W\}=0.
\]
This is quadratic in the physical height \(h\) and does not
divide by a height increment. For \(h e V\ne0\) and
\(M(x)\ne0\), the second equation determines \(\alpha\)
and the gate pays the first. Then the independent \(\beta\)
matches the actual \(X^2h\) read, dividing by \(h V\).
The signed literal row is re-solved after these calibrations.

## 2. Real branch, live heads and repair hull

At the fifth, previously unused real root of \(\pi\), use
the lower quadratic branch. On a rational-radius bracket of
size \(10^{-16}\) about this root's enclosed midpoint,
the replay verifies the positive discriminant, live quadratic
leading term and nonvanishing derivative of
\[
              \pi(x)-\kappa h_-(x)/(xU(x)).
\]
Opposite endpoint signs give the actual contact, narrowed to
width \(10^{-105}\). The physical height is
\(h_-(x)\approx .137124583505987\); the discriminant is
strictly greater than \(1.949\,10^{-6}\), and the scalar
ingress derivative at the enclosed root exceeds \(.03819\).
All donor separation, the \(V\) pivot, the actual nonzero
self tap (about \(.34291130539\)), and the two controls are
checked. The sixth auxiliary \(X^3 h\) read is included with
a degree-four interpolant on the five proper donors. This is
not a high grade-seven dual-space assertion.

There are now five required proper contacts. The monic
\(P_5\) is determined by its values
\(-T(x)xU(x)/h_x\) at all five, so each is exactly a root
of \(K=\pi P_5+\kappa T\). Five rational sign brackets,
one at a large negative abscissa, certify real simple
\(P_5\) roots. The ten disjoint nearby sign brackets for
\(K\) give ten distinct real simple repaired roots. Their
reference scaffold gap exceeds \(.01555\). All retained
and repaired sites, derivatives, cardinal denominators and
weights satisfy the original nonzero guards. The scalar rule
and paired target follow from the previous exact algebraic
residue argument, and the program also re-encloses all
fourteen moments, the paired input equality, the eight
quadratic-mark old hull moments and the omitted target on
the known shallow band. The original prefix rows are
replayed on the same first six chronological columns.

## Replay

With SymPy and python-flint:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The source imports the [five-row packet](../dirk14-boole-quadratic-alias-paired-five/README.md),
which in turn uses the paired-prefix and corrected-orientation
packets on the public generic old bank JSON.
