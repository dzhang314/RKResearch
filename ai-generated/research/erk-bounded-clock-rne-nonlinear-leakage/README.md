# Deterministic RNE exposes nonlinear leakage hidden from every chain

This is a complement to the independently audited five-stage bounded-abscissa conditioning counterexample. It concerns actual binary round-to-nearest coefficient errors and a complete numerical step on a polynomial calibration IVP, rather than only a worst-case derivative norm. No additional application mechanism is counted.

## 1. A fixed stability polynomial and bounded abscissae

For \(m>24\), take the five-stage exact-order-four tableau from the [bounded-abscissa theorem](../erk-bounded-abscissa-chain-conditioning-falsification)
\[
 A\coloneqq\begin{pmatrix}
0&0&0&0&0\\
1/2&0&0&0&0\\
6/m&1/2-6/m&0&0&0\\
0&-12/(m-12)&m/(m-12)&0&0\\
1/2-2m^2&2m^2&0&0&0
\end{pmatrix},\qquad
 b\coloneqq\left(1/6,\ 1/3-m^{-3},\ 1/3,\ 1/6,\ m^{-3}\right)^\top .
\tag{1}
\]
Its abscissae are \((0,1/2,1/2,1,1/2)\). All output weights are positive. A single longest chain has three edges, and all eight order-four elementary weights are exact, as verified independently in the bounded-abscissa proof. For clarity:
\[
 Ac=(0,0,1/4-3/m,1/2,m^2)^\top.
\]
The three quadrature weights at clock \(1/2\) aggregate to \(2/3\); \(b^TAc=1/6\), \(b^TCAc=1/8\), \(Ac^{\odot2}=Ac/2\), and \(b^TA^2c=1/24\). Thus its stability polynomial is the fourth-degree truncated exponential and it has exact order four. The actual signed relative chain condition numbers and the absolute chain factors tend to their minima.

Let
\[
       m=2^k,\quad q=2k+1,\quad u=2^{-q}=\frac1{2m^2},
                    \qquad k\ge5 .
\tag{2}
\]
Use binary round-to-nearest-even of precision \(q\), without exponent clipping. Write tildes for individually rounded coefficients, evaluated exactly thereafter.

## 2. Exact rounded-coefficient asymptotics

The last-row entries satisfy
\[
           \widetilde a_{51}=-2m^2,\qquad
           \widetilde a_{52}=2m^2,\qquad
           \widetilde b_5=m^{-3}.
\tag{3}
\]
Indeed \(2m^2-1/2\) is the midpoint between \(2m^2-1\) and \(2m^2\) in this precision. The latter has even last significand bit. The other two values are exact powers of two or dyadic powers. Consequently \(\widetilde c_5=0\), even though the intended clock is \(1/2\).

The rounded weights are exactly
\[
 \widetilde b_1=\widetilde b_4=\frac16-\frac1{24m^2},
 \qquad
 \widetilde b_2=\widetilde b_3=\frac13-\frac1{12m^2}.
\tag{4}
\]
For example, the spacing near \(1/3\) is \(1/(4m^2)\); the scaled exact \(1/3\) has fractional part \(1/3\) because \(4m^2\equiv1\bmod3\). Subtracting \(m^{-3}\) from \(1/3\) subtracts \(4/m\) in those units. For \(m\ge32\), both values round down to the same grid point. The \(1/6\) case follows by binary scale covariance. In particular
\[
     \sum_i\widetilde b_i-1=-\frac1{4m^2}+\frac1{m^3}
                        =-\frac u2+O(m^{-3}).
\tag{5}
\]

Within the first four rows, only the two nonzero entries in row four need rounding. Since \(|a_{42}|=O(1/m)\), its absolute rounding error is \(O(u/m)=O(m^{-3})\). For \(m\ge4096\),
\[
  a_{43}=1+\frac{12}m+\frac{144}{m^2}
                                  +\frac{1728}{m^2(m-12)}
\]
has last term less than \(1/(2m^2)\). The first three terms form a point on the exact spacing \(1/m^2\) near one. Hence \(\widetilde a_{43}=1+12/m+144/m^2\) and its error is also \(O(m^{-3})\). All remaining first-four entries are exactly representable. The first four rounded output weights satisfy
\[
    \widetilde b_i=(1-u/2)b_i+O(m^{-3}),\qquad 1\le i\le4 .
\tag{6}
\]

For a tree \(t\) of order at most four, the first-four-stage contribution \(b^{\top}_{1:4}\Phi_t(A)_{1:4}\) is a fixed polynomial in uniformly bounded coefficients. Equations (4)–(6) imply that its rounded contribution differs by \(-u/2\) times its original value plus \(O(m^{-3})\). The fifth-stage contributions are listed exactly below; the columns are elementary weights before and after rounding, restricted to that one output stage.

| Weight vector | Intended fifth contribution | Rounded fifth contribution |
|---|---:|---:|
| \(1\) | \(m^{-3}\) | \(m^{-3}\) |
| \(c\) | \(1/(2m^3)\) | \(0\) |
| \(c^{\odot2}\) | \(1/(4m^3)\) | \(0\) |
| \(Ac\) | \(1/m\) | \(1/m\) |
| \(c^{\odot3}\) | \(1/(8m^3)\) | \(0\) |
| \(CAc\) | \(1/(2m)\) | \(0\) |
| \(Ac^{\odot2}\) | \(1/(2m)\) | \(1/(2m)\) |
| \(A^2c\) | \(0\) | \(0\) |

In particular each intended contribution is \(O(1/m)\), so the first-four contribution tends to the exact target \(1/t!\). Let
\[
           r_t(q)\coloneqq t!\,\widetilde b^\top
                                \Phi_t(\widetilde A)-1 .
\tag{7}
\]
The preceding table proves
\[
 r_t(q)=-u/2+O(m^{-3}) \quad
   \text{for seven of the eight paid trees,}
\tag{8}
\]
and, for the rooted tree \(t_*\) with one leaf and a two-vertex chain attached to its root (weight vector \(CAc\), \(t_*! =8\)),
\[
                r_{t_*}(q)=-4/m-u/2+O(m^{-3}).
\tag{9}
\]
All four paid normalized chain residuals therefore satisfy \(r_{\mathrm{chain}}/u\to-1/2\), while \(r_{t_*}/u=-8m-1/2+O(m^{-1})\) diverges. Longer chains still vanish. Equivalently the nonlinear order-condition error is of size \(4\sqrt{2u}\), not \(O(u)\), despite the uniformly small chain leakage.

This is actual deterministic RNE on every member of an unbounded precision subsequence, not an adversarially chosen perturbation. The exact tableau's nonlinear derivative norm predicted the possibility; here the ordinary rounding does realize it. Other coefficient phases or fixed-precision families need not behave identically.

## 3. A complete exact polynomial IVP step

Consider the mathematical calibration
\[
            x'=1,\qquad z'=x,\qquad y'=xz,
                      \qquad (x,z,y)(0)=(0,0,0).
\tag{10}
\]
The exact flow is \(x=t,z=t^2/2,y=t^4/8\). An explicit RK step of length one has stage coordinates \(X=c,\ Z=Ac\) and output
\[
              (b^\top1,\ b^\top c,\ b^\top CAc).
\tag{11}
\]
This follows directly from the triangular dependencies; there is no omitted higher-order term. All the intended tableaux (1) reproduce the exact endpoint. The exact rounded-coefficient map has errors \(O(u),O(u),r_{t_*}/8\), the last equal to \(-1/(2m)-u/16+O(m^{-3})\).

Now implement the direct Butcher row-order computation natively in precision \(q\), rounding products and sum additions independently, with no fused operations and no exponent clipping. The first-four stage computations and their output terms involve a fixed finite expression DAG of uniformly bounded numbers. Their native rounding discrepancies from the exact rounded-coefficient map are \(O(u)\) (an immediate induction over the bounded addition/multiplication DAG). At stage five:
- the two large coefficients in the \(X_5\) row cancel exactly by (3), so \(X_5=0\);
- \(Z_5=m^2\) exactly because \(X_1=0\), \(X_2=1/2\);
- \(X_5Z_5=0\) exactly.

Thus no uncontrolled large intermediate roundoff spoils the comparison: the only nonzero fifth-stage output term is the exact dyadic \(b_5\) in the first component. The arithmetic discrepancy of the native result from the exact rounded-coefficient map is \(O(u)\). Its total actual third-component error is consequently
\[
                       -\frac1{2m}+O(u).
\tag{12}
\]
The intended exact truncation error is zero, the coefficient leakage is of order \(\sqrt u\), and the additional arithmetic error is of order \(u\).

As a linear control, consider the four-component triangular chain \(x_1'=1,x_{j+1}'=x_j\), all zero initially, over the same unit step. Its exact endpoint is \((1,1/2,1/6,1/24)\). The exact rounded map has errors \(O(u)\) by (8). Native first-four stage computations are bounded as above; at stage five the stage coordinates are \(0,m^2,0,0\), since the predecessor stages one and two have higher coordinates zero. Its only nonzero large-derived output term is \(b_5m^2=1/m\), computed exactly. The native arithmetic discrepancy and total error are therefore both \(O(u)\).

Same intended stability polynomial, same exact order, near-ideal chain conditioning, and ordinary RNE, yet a nonlinear test has a parametrically larger actual error than the complete linear chain test. This is not evidence about prevalence among applications or an optimized practical tableau. It is an exact falsification of a universal chain-only accuracy predictor even in bounded-clock positive-output families.

## 4. Exact replay and observed calibration

The dependency-free rational script reproduces every RNE operation by integer significand comparison and exact midpoint tie-to-even. It checks all eight intended weights and the exact rounding identities for each integer \(5\le k\le128\), the scaled asymptotic remainder for \(k\ge12\), and both native polynomial calibrations. The largest sampled arithmetic discrepancy in either calibration is \(0.5625u\), and the maximum sampled native linear-control total error in the infinity norm is exactly \(u\). These numerical constants are finite replay results, not asserted all-\(k\) sharp bounds.

At \(q=53,m=2^{26}\), the exact native mixed third component is \(16777215/134217728\), with total error
\[
                   -1/134217728=-7.450580596923828\,10^{-9}.
\]
The exact native linear-control infinity error is \(u=2^{-53}\), while the nonlinear arithmetic discrepancy from the rounded-coefficient exact map is at most \(0.50000003u\) in this sample. Thus the large total error is coefficient quantization, not the additional arithmetic roundoff. At \(q=113,m=2^{56}\), the native mixed third error is exactly \(-2^{-57}\). These cases use the specified precision with no overflow/underflow.

The exact rational RNE replay was independently cross-checked against the already published direct Butcher MPFR stepper at all eight displayed precisions (16 native output vectors); each dyadic coordinate agrees exactly. The mathematical proof was independently reviewed. Run the companion reproduce.sh with the earlier research directory as its source argument; the JS check alone is dependency-free, while the independent MPFR comparison uses the pinned Python environment. This is an exact mathematical/numerical falsification, not a new independent application mechanism or native Lean proof.
