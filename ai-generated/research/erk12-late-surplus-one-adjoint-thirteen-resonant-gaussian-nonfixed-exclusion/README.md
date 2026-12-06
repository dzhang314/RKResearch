# A Gaussian resonant label forces the other cubic-varying label to be fixed

**Theorem.** In the real nineteen-stage, thirteen-clock minimal-interior-donor chart with two cubic-varying fibres, the resonant abscissa \(e=2s\) and the second varying abscissa \(H=sh\) cannot both be nonfixed if \(e\) is Gaussian. Since \(e\) is already nonfixed, a Gaussian \(e\) now requires a **fixed** second varying label. This theorem excludes the whole nonfixed-secondary branch, including the previously reduced finite catalogues. It does not exclude the fixed-secondary case or change the unrestricted 19–20 stage interval.

Suppose \(e\) is Gaussian and \(H\) nonfixed. The [nine-stage chronology](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-prefix/README.md) in normalized units is
\[
                       0,\ f/s,\ 1,\ 2,\ 2,\ h,\ h,\ a,\ b,
\]
where the two cubic classes at each changing label differ and \(sa,sb\) are the two ordinary Gaussian sites, in physical order. In particular **no stage of the last clean abscissa \(b\)** is a predecessor of any stage in this prefix. The first positive fixed stage is not needed in the following argument.

## Six explicitly known columns in a four-dimensional space

On the five labels \(1,2,h,a,b\), put \(D=\operatorname{diag}(1,2,h,a,b)\), \(g=(Z-hI)(Z-2I)\mathbf v\), and \(k=\psi-g\), where \(\psi=\chi+(h+7)(Z-2I)\mathbf v/4\). The fibrewise-constant grade-six defect space on these labels is
\[
                         W=\operatorname{span}(g,Dg,k,Dk).
\]
Use \(B(z)=z^2(z-2)^2/4,\ J_0(z)=z^3(3z^2-15z+20)/48\), and define the two scalar polynomials
\[
     S(z)=J_0(z)-\tfrac54(z-h)B(z),\qquad
     N(z)=z(z-1)(z-2)(z-a)(z-h).
\]
The actual column \(k\) agrees with \(S\) on \(0,1,2,h,a\), including both cubic classes at 2 and \(h\). At the ordinary Gaussian \(a\), this is the [original three-predecessor scalar quartic identity](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-first-donor/README.md): \(\psi_a=J_0(a)+g_a-\tfrac54(a-h)B(a)\) without assuming alignment. Its remaining entry is \(k_b=-(\omega_e/3+\omega_a S(a))/\omega_b\). All entries of \(k\) are therefore explicit in \(h\). The entries of \(g\) on \(a,b\) are not themselves known, but its zero Gaussian mean forces \(\omega_a g_a+\omega_b g_b=0\) and \(g_a\ne0\). Since the two other potentially nonzero entries are suppressed at \(1,2,h\), the following column is known with no free amplitude:
\[
            d=(D-I)g/g_a
             =(0,\ 0,\ 0,\ a-1,\ -(\omega_a/\omega_b)(b-1))^\top
             \in W .
\]
Indeed \(g\) is zero at \(2,h\), and \(D-I\) kills its remaining non-Gaussian value at 1.

The fixed marker \(m_z=F(sz)\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), also belongs to \(W\). Two further known columns in \(W\) are the values at these labels of
\[
                       I_N(z)=\int_0^z N(w)\,dw,\qquad
                       I_S(z)=\int_0^z S(w)\,dw .                     \tag{1}
\]
Here one must **not** require \(S(b)=k_b\) or \(N(b)=0\). At every clean predecessor in the nine-stage prefix, \(S\) agrees with \(k\) and \(N\) is zero, precisely because \(b\) is last and is not repeated in that prefix.

For completeness, take \((P,\mathbf q)=(S,k)\) or \((N,0)\), let \(L=A/s,\theta=f/s\), and form the actual sixth-grade defect
\[
        I_P(\mathbf z)-LP(\mathbf z)+L\mathbf q
                                     -2P(\theta)\mathbf v/\theta .
\]
The scalar moment discrepancy has grade at most six and \(L\mathbf q\) extends a genuine fifth-grade defect (or zero). On every clean row up to and including the first \(b\), the actual clean-predecessor values coincide as just stated, while the dirty incoming sum is \(-2v_i/\theta\) and \(\mathbf q\) vanishes there. Hence the displayed defect really takes the value \(I_P(z_i)\) on all seven nonfixed clean stages of the prefix. It takes equal values on two different cubic classes at each changing label and is therefore constant on the whole of both local rank-two fibres. The other fibres have rank one. Restriction to the five labels proves (1).

## Two residual quintics have no common root

In the ordered coordinates \(1,2,h,a,b\), take the two five-by-five determinants with rows \(d^\top,k^\top,(Dk)^\top,m^\top\), and final row \(I_N^\top\) or \(I_S^\top\). All five rows come from \(W\), so both determinants must vanish. Apart from the single indeterminate \(h\), every coefficient is fixed by the choice of donor and the ordered Gaussian sites.

Each determinant has degree at most **eight** in \(h\). On the four known labels, \(d,m\) are constant while \(k,Dk,I_N,I_S\) are affine in \(h\). The leading coefficient of \((D-I)k\) there is exactly \((5B(a)/4)d\): it vanishes at \(1\) and \(2\), follows from the formula for \(S(a)\) at \(a\), and the zero Gaussian mean gives its value at \(b\). Thus one can replace \(Dk\) by
\((D-I)k-h(5B(a)/4)d\), whose entries at all four known labels are constant. At the variable label the five rows have respectively zero, degree at most five, at most six, at most six, and at most six. In a determinant term using that variable column the remaining four entries from fixed columns have total degree at most two. This proves the bound.

Both polynomials vanish identically at \(h=0,1,2\): at zero the variable column is zero; at 1 or 2 it repeats the corresponding fixed column since \(S(h)=J_0(h)\). Divide by \(h(h-1)(h-2)\). This removes no allowed value: the labels are distinct, \(h\ne0\) is nonfixed and the [coincident first label was excluded](../erk12-late-surplus-one-adjoint-thirteen-gaussian-first-clock-exclusion/README.md). The residual polynomials have degrees at most five.

There are five donor choices, three choices of the resonant Gaussian \(e\), and two orders for \(a,b\). At the common number-field place above \(10{,}000{,}019\) the verifier computes both polynomials by exact interpolation, finds degree eight for each, and finds precisely the three structural factors in their common gcd in **all 30 assignments**. The full-degree quintic reductions therefore have nonzero resultant. All fixed-scalar divisions are units at this place, so a common root in characteristic zero is impossible. The calculation assumes no integrality of an individual tableau coefficient and does not reconstruct fictitious stage weights.

Run the shared input verifier and the exact Python replay with SymPy and python-flint. This is a scoped real-stage exclusion, not an unrestricted lower bound or a new Lean-native certificate.
