# An all-dirty SDIRK8 trace directly in the paid curve coefficients

This is an exact characteristic-zero consequence of the [all-dirty simple complete intersection and weights](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md) for strict ten-stage SDIRK order at least eight. Let \(t=x-m\) be the centered diagonal-one clock, \(2m=1/\gamma\), and all ten physical \(g_i\ne0\). Write the actual paid equations
\[
 U=L_4-g(A_2+Bg),\qquad V=L_3-g(D_3+F g),
\]
with \(B\ne0,\ A_2=a_0+a_1t+a_2t^2,\ D_3=d_0+d_1t+d_2t^2+d_3t^3,\ \deg F\le1\). Use \(L_3=t^3-3m^2t/5\), \(L_4=t^4-6m^2t^2/7+3m^4/35\). Then
\[
\begin{aligned}
 \sum_i \frac1{g_i}&=10d_3+\frac{10d_1}{m^2}
                              -\frac{35}{2m^4}(a_0+m^2a_2),\\
 \sum_i \frac{b_i}{g_i}&=\frac53 d_3+\frac{10d_1}{9m^2}
                              -\frac{35}{12m^4}(a_0+\tfrac53m^2a_2).
\end{aligned}
\]
Combining these with the genuine [normalized nilpotent trace](../sdirk-eight-all-dirty-seven-constant/README.md#the-trace-gate-and-its-normalization), \(\sum 1/g_i=m\sum b_i/g_i\), gives the linear coefficient row
\[
 0=(10-\tfrac53m)d_3
    +\frac{10-\tfrac{10}9 m}{m^2}d_1
    -\frac{35}{12m^4}\big((6-m)a_0+m^2(6-\tfrac53m)a_2\big).
\]
It has no clock-splitting denominator or assumption of nonzero grouped pure mass. The argument does not assume the quartic/quintic projection has simple roots. It is not a new stage lower bound.

## Factor conventions and separation of the relevant poles

Let \(D\) be the monic product of all doubled clock factors, and set
\[
 q=L_3-f L_4,\quad f=F/B,\quad
 q=D N,\quad D_3-f A_2=D M,\quad S=L_4 M^2-A_2 M N-BN^2.
\]
This uses \(P=B D_3-F A_2\ne0\), ensured by the [all-dirty clock census](../sdirk-eight-all-dirty-clock-census/README.md). The [fibre residue proof](../sdirk-eight-all-dirty-clock-census/FIBRE-RESIDUES.md) gives \(D^2S\) as the entire paid degree-ten clock polynomial up to nonzero factor. The actual D roots are distinct; \(S\) has exactly the singleton roots, all simple, and no overlap with D. The polynomials \(M,N\) are coprime: a common root would be a root of \(S\) of multiplicity at least two, contrary to this exact identification. At an S root both \(M,N\) are nonzero and \(g=N/M\). At an actual D root neither \(M\ne0\) nor \(N\ne0\) is assumed. At **every** root of \(q\), even repeated, \(L_4\ne0\) since \(q\equiv L_3\bmod L_4\) and consecutive monic Legendre polynomials are coprime. At a root of \(N\), consequently, \(S=L_4 M^2\ne0\). In contrast to \(q\), the fixed \(L_4\) polynomial itself has simple roots; this is verified in the exact quotient replay.

Let \(H_3=I(L_3^2)=4m^6/175\) using the normalized ordinary average, and \(\boldsymbol\nu=\mathbf b\odot\mathbf g\). The exact Cauchy fractions give, at a D label \(d\),
\[
 \sum_{i:t_i=d}\nu_i=\frac{H_3 M(d)}{D'(d)S(d)},\qquad
 \sum_{i:t_i=d}\nu_i g_i=\frac{H_3 N(d)}{D'(d)S(d)}.
\]
At an S, \(b_i/g_i\) is the residue of \(H_3 M^3/(D S N^2)\). No division by \(M(d)\) or \(N(d)\) occurs here.

## Weighted inverse sum through the fixed quartic

In this section rational residues mean Laurent coefficients of \((T-t_0)^{-1}\) over an algebraic splitting field. Their finite sum equals the coefficient of \(T^{-1}\) at infinity by partial fractions; no complex analytic assumptions are needed. Put \(A=A_2,L=L_4\) and consider
\[
 \mathcal R=\frac{H_3 M^3}{D S N^2},\qquad
 \mathcal R_D=\frac{H_3[M(A^2+BL)+ABN]}{D S L^2}.
\]
The residue of \(\mathcal R_D\) at a D root is the actual sum of \(b_i/g_i\) there. Indeed \(1/g_i=(A+Bg_i)/L\) on that double, and \((A+Bg_i)^2=A^2+BL+ABg_i\) by \(U=0\). Pair it with the two genuine \(\boldsymbol\nu\) aggregates above. At \(N\setminus D\), \(\mathcal R_D\) is regular, even if \(N\) vanishes doubly or triply.

The polynomial factorization verified in the replay gives the global rational identity
\[
              \mathcal R_D-\mathcal R
              =-H_3\left(\frac{M}{q N L}+\frac{A}{q L^2}\right).
\]
The only poles of \(\mathcal R\) are at S or \(q\); its \(T^{-1}\) coefficient at infinity is zero. Thus the actual weighted sum is the residue sum of \(\mathcal R_D-\mathcal R\) over *all distinct roots* of \(q\), with the true Laurent multiplicities retained. The displayed difference also has zero \(T^{-1}\) coefficient at infinity, so this is
\[
 \sum_i b_i/g_i =
  H_3\sum_{\ell:L(\ell)=0}\operatorname{Res}_\ell
         \left(\frac{M}{q N L}+\frac{A}{q L^2}\right).
\]
All these poles now lie on the fixed simple \(L\). The sum is valid if a physical S is itself a root of \(L\): the actual S residues came from \(\mathcal R\), not \(\mathcal R_D\).

At such \(\ell\), \(q=L_3,\ N=L_3/D,\ q'=L_3'-f L'\). Hence the residue at \(\ell\) is
\[
  \frac{D_3}{L_3^2 L'}
       +\frac{A'}{L_3 (L')^2}
       -\frac{A L_3'}{L_3^2 (L')^2}
       -\frac{A L''}{L_3 (L')^3},
\]
with all terms evaluated at \(\ell\). The first combining identity is \(DM+fA=D_3\). The double-pole correction for \(A/(qL^2)\) follows from \(L=L'(\ell)(T-\ell)+L''(\ell)(T-\ell)^2/2+\cdots\).

## Unweighted inverse sum and the infinity terms

At D the two physical reciprocals add to \(A(d)/L(d)\). At S, their summed reciprocal values arise as the simple residues of
\[
 \mathcal Z=\frac M N\,\frac{S'}S.
\]
At an arbitrary root of \(N\), the difference of \(\mathcal Z\) from
\[
  \mathcal Z_0=\frac{M L'}{N L}+\frac{2M'}{N}
                                 -\frac{A N'}{L N}
\]
is regular. Indeed \(S=L M^2(1-C N-E N^2)\), with \(C=A/(LM)\), \(E=B/(LM^2)\) regular at all \(N\) roots. In the logarithmic derivative of the last factor, the only term not divisible by \(N\) in the local regular ring is \(-C N'\). Multiplying by \(M/N\) yields the formula without assuming simple \(N\).

The \(T^{-1}\) coefficient of \(\mathcal Z\) at infinity equals that of \(M L'/(N L)+2 M'/N\). If \(\deg M<\deg N\), both vanish. Otherwise \(\deg M=\deg N=j\) since \(\deg q\ge3\) and \(\deg(DM)\le3\). With \(M/N\sim\mu\), we have \(\deg S=4+2j\) by its uncanceled leading term, so each coefficient equals \((4+2j)\mu\). Also \(A q'/(L q)\) has zero \(T^{-1}\) coefficient. Combining the \(A N'/(L N)\) residues with the D terms \(A(d)/L(d)\) is exactly taking the residue of \(A q'/(L q)\) at \(q=0\), including overlapping D/N roots. Moving these sums to the fixed quartic leaves
\[
  \sum_i 1/g_i
  =\sum_{\ell:L(\ell)=0}\left(\frac{M(\ell)}{N(\ell)}
             -\frac{A(\ell)q'(\ell)}{q(\ell)L'(\ell)}\right)
  =\sum_{\ell:L(\ell)=0}\left(\frac{D_3(\ell)}{L_3(\ell)}
             -\frac{A(\ell)L_3'(\ell)}{L_3(\ell)L'(\ell)}\right).
\]

## Exact coefficient evaluation and scope

Set \(t=m x\) so \(L_k=m^k\ell_k(x)\). To evaluate the simple fixed-root sums, use the trace of multiplication on \(\mathbb Q[x]/(\ell_4)\) with basis \(1,x,x^2,x^3\). It is the sum of evaluations at the four roots in a splitting field, and the exact replay constructs the inverses of \(\ell_3,\ell'_4\) modulo \(\ell_4\). In degrees zero through three the \(D_3\) constants are \((0,10,0,10)\) for the first sum and \((0,10/9,0,5/3)\) for the second after multiplying by \(4/175\). In degrees zero through two the \(A_2\) constants are \((-35/2,0,-35/2)\) and \((-35/12,0,-175/36)\), respectively. Powers of \(m\) restore \(m^{i-3}\) on each \(d_i\), and \(m^{i-4}\) on each \(a_i\).

For \(F=0\) at eight clocks one has \(D_3=(t^2+\rho t+\rho^2-3m^2/5)M\), so \(d_3=M'\), \(d_1=\rho M(\rho)-3m^2M'/5\). The two formulas reduce to the [earlier uniform \(F=0\) trace](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md#uniform-f0-trace-retaining-canceled-doubled-masses). The two statements here, however, continue to both affine \(F\) traces and every live clock multiplicity in the all-dirty complete-intersection scope.

Run **python check_trace_coefficients.py** (SymPy 1.14) for the exact coefficient, polynomial cancellation, and \(F=0\) consistency checks. The residue and support arguments are source mathematics, not an end-to-end Lean theorem.
