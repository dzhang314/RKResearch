# Actual oriented old-pair motion of both polar eighths

The [two exact polar scalar-plus-eight fixtures](../dirk14-diffuse-d2-direct-signed-degree-five-polar-eights/README.md) extend locally to genuine families with a moving old pair. Retain the original exact first six and the physical regular auxiliary-pole condition $E=0$. On both branches, the physical scale and eighth clock move with the old pair. This is stronger than a free old orientation alone, but does not assert a ninth.

The [cross-product orientation](../dirk14-diffuse-d2-direct-signed-degree-five-transverse-old-orientation/README.md) gives a real analytic local parameter $a$ on the curve $\chi(a,b)=0$; $b=b(a)$ and $db/da\in(1.475,1.476)$ at the actual interior pair. The changing paired degree-six coefficient is not a divisor. Keep the same simple radical branch for the actual seventh self $d_7$ in $E(d_7)=0$.

At a varying old pair the scale-first Jacobi test uses the full range $0\le j\le5$ in the evaluation difference of $U(a)J_6(b)-U(b)J_6(a)$. Thus add the actual $J_5$ term with coefficient
$$
 \frac{J_5(a)J_6(b)-J_5(b)J_6(a)}{\mu(J_5^2)}
$$
to the earlier degree-four test. This term is exactly zero at the original pair but its **old-pair derivative contributes**. The total scale polynomial has degree at most five, and the full old endpoint necessity and sufficiency are unchanged by this addition. Use the same true remaining quartic receiver equation and full-earlier-seven-hull marked determinant at the new scalar inputs.

Denote these three actual continuing equations by $\Phi(\tau,\eta,x_8,a,b)=0$. At the certified reference roots they are the original three equations, with the same Jacobian in $(\tau,\eta,x_8)$. The replay checks this real $3\times3$ determinant and the compensated derivative
$$
 \begin{pmatrix}\tau'\\ \eta'\\x_8'\end{pmatrix}
 =-(\Phi_{\tau,\eta,x_8})^{-1}
       (\Phi_a+\Phi_b\,b').
$$
The first determinant lies in $(-6.51,-6.50)10^{-26}$, the second in $(1.08,1.10)10^{-26}$. The respective derivative triples lie in
$$
 (-29.14,-29.13)\times(6.25,6.26)\times(-.01624,-.01623),
$$
$$
 (-242.23,-242.22)\times(5.41,5.42)\times(6.23,6.24).
$$
These are strict outward bounds at the exact two points, not estimates over a wide interval. The real implicit-function theorem and all the strict original clock, mark, cofactor, weight and scalar root guards give an actual nearby signed scalar and eight-row construction. The old orientation and degree stratum really move as well. The checked original old restore denominators remain live nearby; no simultaneous forward restoration is constructed. A ninth still requires its two true high comparisons.

With Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
