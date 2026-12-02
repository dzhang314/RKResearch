# No separated seventh preserving these fixed nonlinear rank-three flags

This is a **fixed six-row** consequence of the [positive scalar-plus-six fixture](../dirk14-diffuse-d2-nonlinear-g-seven-scalar-six/README.md), not a uniform exclusion of varying the early heights or clocks. It tests any separated seventh clock, even one not on that fixed scalar rule. A coincident seventh and changed low flags are outside its scope.

Let \(F_6\) be the monic hull of the six prior literal clocks. Divide each true input \(Y^jg=F_6 q_j+r_j\), \(j=0,1,2\), with \(\deg r_j\le5\). Let \(C(r)=\sum_{k=0}^5 [Y^k]r\,T_k\), where the six true scalar polynomials \(T_k\) are from the predecessor. The genuine marked output ratios are \(V_0=H,\ V_1=S,\ V_2=Q\) of degrees at most \(1,2,4\), each uniquely bound on actual old proper rows. Write \(A_j=g V_j-C(r_j)\). At a new clock \(y\), a genuine row paying exactly these scalar and marked outputs must give
\[
                 q_j(y)\,z=A_j(y),\qquad z=(\mathrm{row})(F_6),\qquad j=0,1,2 .
\]
It follows, **without any division by \(q_j(y)\), \(g(y)\), or a row tap**, that both \(q_0A_j-q_jA_0\) vanish at \(y\) for \(j=1,2\). Their exact divisibility by \(F_6\) follows because all three original marked readings and scalar readings already hold on each of the six prior physical donor prefixes. Each \(A_j\) itself vanishes there. On a separated seventh the divided polynomials must therefore both vanish.

The outward replay proves degree seven for the first divided polynomial, isolates seven distinct simple real zeros, and checks the strict signs \((-,+,+,+,+,+,-)\) of the second divided polynomial on those roots. Every absolute separation from zero is greater than \(0.008\) in this normalization. The seventh-degree count rules out any other root of the first gate. This treats possible polar first-cofactor zeros too, since the common-zero necessity does not use a pivot inverse.

Requires Python 3, SymPy, python-flint, and the pinned actual nonlinear scalar-six predecessor and its transitive inputs.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
