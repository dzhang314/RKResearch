# Every real sixth coefficient occurs at order five in six stages

**Theorem.** The stability polynomials of real six-stage explicit Runge–Kutta tableaux of ordinary order five are exactly
\begin{equation}
 R_\alpha(z)\coloneqq\sum_{k=0}^{5}z^k/k!+\alpha z^6,
 \qquad \alpha\in\mathbb R .
\end{equation}
If \(\alpha\) is rational, the tableau can be chosen rational. No sign, internal-abscissa, or coefficient-size restrictions are imposed.

The degree bound follows from explicitness; the chain conditions fix the coefficients through degree five. The remaining issue is realizing every sixth coefficient without losing any of the branching-tree conditions. We use the fifth-order member of the [Dormand–Prince family](https://doi.org/10.1016/0771-050X(80)90013-3), §2 and equation (3.2). Its seventh output weight is zero, so the seventh stage can be discarded for the single fifth-order method.

## Choose abscissae to realize the coefficient

Take the abscissae
\begin{equation}
 \mathbf c\coloneqq(0,2u/3,u,v,1/2,1)^{\mathsf T}.
\end{equation}
The construction below gives \(\alpha=v(2-5u)/240\). For \(\alpha\ne0\), choose \(u\) to be a sufficiently large positive integer and put \(v=240\alpha/(2-5u)\). Then \(v\ne0\) and \(v\to0\), so the five quadrature nodes \(0,u,v,1/2,1\) are eventually distinct. The numerators of the two quadrature weights used as divisors are, up to nonzero constant factors,
\begin{equation}
 10uv-5u-5v+3,\qquad 10uv-10u-10v+9 .
\end{equation}
Both have nonzero linear growth in \(u\), since \(uv\) stays bounded. Thus every required denominator is nonzero for sufficiently large \(u\). For \(\alpha=0\), take \(u=2/5\) and \(v=3/5\); all denominators are again nonzero. The order is exactly five: the six-vertex chain fails unless \(\alpha=1/720\), and for that coefficient one can choose \(u\) large enough that the six-vertex bush residual \(-(u+v-1)/120\) is nonzero.

## Reconstruct the actual tableau

- Use \(b_2=0\). The other five weights integrate the Lagrange cardinal polynomials on \(0,u,v,1/2,1\) over \([0,1]\).
- Begin with \(a_{21}=2u/3\), \(a_{32}=3u/4\), \(a_{42}=3v^2(3u-2v)/(4u^2)\), and \(a_{43}=v^2(v-u)/u^2\).
- Determine \(a_{52}\) by \(\sum_{i=3}^5 b_i(1-c_i)a_{i2}=0\), and then \(a_{62}\) by \(\sum_{i=3}^6 b_i c_i a_{i2}=0\). Set \(a_{65}=b_5/(2b_6)\).
- In each of rows 5 and 6, solve for columns 3 and 4 using \((A\mathbf c)_i=c_i^2/2\) and \((A\mathbf c^{\odot2})_i=c_i^3/3\). The coefficient matrix for the two unknowns has determinant \(uv(v-u)\).
- Fill column 1 in rows 3–6 by the row sums \(c_i\); all other entries are zero.

The unique six-vertex chain path gives the coefficient
\[
 \mathbf b^{\mathsf T}\!A^5\mathbf1
   =b_6a_{65}a_{54}a_{43}a_{32}a_{21}
   =v(2-5u)/240.
\]
The standalone symbolic replay constructs these rows, enumerates the 17 original rooted trees through order five, checks every order equation as an exact rational-function identity, and checks the displayed chain and bush identities. It also checks a finite rational witness at \(\alpha=0\). Run `python3 -B replay.py` with SymPy. This is an exact symbolic certificate, not a Lean formalization.
