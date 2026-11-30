# The non-gap alternate literal star excludes a genuine silent eighth without equal weights

In the strict ten-stage order-eight real one-defect, nine distinct nonfirst clocks, eight ordinary sites and one extra reverse-live quiet site chart, assume the quiet site is **physical eighth**, \(T\) is genuinely quadratic, \(S\) is a genuine nonzero mixture of the shifted cubic and quartic, and \(S,T\) are coprime. On the **literal star front**, the *alternate* fifth law away from the first-law intersection is impossible. We use no unweighted nodal derivative comparison. The statement holds over ordered fields through the real-rank argument, not a blanket characteristic-zero exclusion of all shape rank loss. The first star-gap law including the literal intersection, arithmetic fronts, noncoprime shapes, and all other degrees are outside this statement. The unrestricted real interval remains **10–11**.

## Four true ordinary heads give the actual missing quartic

Use normalized clocks \(X=c/\gamma,t=1/\gamma-1\). Let the actual ordered early clocks be \(A,B=2\pm\sqrt 2,s=c_4/\gamma,Y=c_5/\gamma\), \(U=t+1\ne0\); write \(C,L\) for the normalized shifted cubic/quartic. Put \(x=t-4\), \(n=x^4+30x^2-40x+105\), \(d=8x^4+20x^3+180x^2+100x+220\). Here \(n(s+Y)=d\) and \(2Y-3s+1\ne0\). The [literal fifth and rank-four proof](../sdirk-eight-coprime-mixed-quartic-alternate-star-real-rank-four/README.md) forces \(h_Y=H_4(Y)\), so the true quadratic/cubic/quartic shape is given by the five signed maximal minors of the four head equations. The shape cannot have lower rank over an ordered field: the source includes a sum-of-squares obstruction to its rank-loss discriminant. It does not infer rank from a finite prime. All four head clocks are ordinary and coprimality makes their amplitudes nonzero.

Put \(q=sY\). Normalize the five coefficients \((T_0,T_1,T_2,a,b)\) using only \(n^{10}\), a genuine positive scalar; \(S=aC+bL\). The signed cofactor yields \(T^2L+S R=\operatorname{lc}(T)^2D_8\) up to the actual common scaling. Its cubic \(R\) is uniquely calibrated by the four true ordinary head pegs. The symmetric interpolation in `alt_shape.py` divides out their nodal quartic; the resulting proper missing ordinary quartic \(W(X)\) has degrees \((4,5,36)\) in \((X,q,t)\). The scale removed is a product only of powers of \(n\) and the true nonzero fourth Legendre graph pivot \(D_L\). The latter cannot vanish because the two actual literal graph corrections both have residual \(1/4\). The symmetric interpolation denominator \(N_H\) is proportional up to nonzero powers of \(n\) to \(H_4(s)H_4(Y)\), which is nonzero on this all-heads-ordinary chart. The replay also checks the fit by an independent four-peg cardinal interpolation on a split control grid.

## The two genuine gap equations

Let \(u=(c_{10}-c_9)/\gamma\), \(k=1+2u-u^2\), \(\phi=u^3-4u^2-u+2\). The [corrected actual quiet-eighth law](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md) retains \(\phi=0\) and \(2h(t-u)=kh(t)\). Both terminal and penultimate are **ordinary**, so define
\[
 F=W(t),\quad J=(W(t-u)-W(t))/u,\quad H=2S(t-u)T(t)-k S(t)T(t-u).
\]
The nonzero actual gap pays the exact difference quotient. A physical solution zeros \(F,J,H,\phi\); there is no derivative or equality of original quadrature weights. Taking the monic cubic norms in \(u\) for \(J,H\) gives \(G_1,G_2\) of bidegrees \((15,105),(12,93)\) in \((q,t)\), while \(F\) has bidegree \((5,36)\). The two norms are separate **necessary** equations; they do not falsely identify two different residue roots of \(\phi\) as an actual common gap. No nonconstant factor is divided from either norm.

The original fixed-grade Sylvesters \(P=\operatorname{Res}_q(F,G_1),Q=\operatorname{Res}_q(F,G_2)\) have exact degrees **1059, 882**. A physical finite common \(q\) makes both vanish even if some leading coefficient drops. Their exact rational gcd has only four irreducible factors:
\[
 (\deg f,\mathrm{multiplicity})=(4,60),(6,12),(9,3),(12,6).
\]
The remaining coprime rational projectors have degrees **648** and **471**.

## Exact saturation of every candidate field

Take each original full field \(K=\mathbb Q[t]/f\). At degree four \(n\) vanishes identically, impossible by \(3n=3x^4+10(3x-2)^2+275>0\). At degree six the genuine quadratic leading coefficient \(T_2\) vanishes identically as a polynomial in \(q\). Neither field can contain a physical point. At degree nine the exact monic degree-five parent \(F(q)\) has a single linear gcd with the true guard \(D_L\). At degree twelve it has a linear gcd twice with \(a\), the genuine nonzero cubic coefficient of \(S\). Divide **in the original field** to remove just those physical nonunits. The remaining parents have degrees four and three, respectively, and the gcd with the corresponding guard is one. In *each original field*, the gcd of this monic parent, \(G_1\) and \(G_2\) is **one**. This is exact characteristic-zero emptiness after the real-rank ingress, not an inference from a modular factor pattern.

For an independent two-place certificate, at 65537 and 65521 the two quotient projectors retain their original degrees and are coprime. At each irreducible component of the degree-nine and degree-twelve fields, the retained monic \(q\)-parents have their full degrees and yield a unit resultant against a combination of both true gap norms. CRT/Bézout includes all residue factors. A third place 12289 checks both literal embeddings, reconstructs the actual four-peg ordinary quartic and compares the two gap resultants directly; an independent fixed-grade evaluation grid exceeds the degree bound of both *whole* original Sylvesters. The downstream Lean gate proves the concrete modular Bézout identities, not the entire tableau-to-rank extraction.

Run `python3 -Bu certify.py` and `python3 -Bu direct.py` with python-flint 0.9.0 and SymPy. They use the public rank-four and reflected literal source packets with their documented predecessors; no numerical data or large projection cache is needed. `stock.py LEAN EMPTY_DIRECTORY` checks the proof and a public consumer on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
