# The high seed-supported rank-seven width-26 case is impossible

Over the reals, take an original strictly explicit order-16 tableau of width 26 with \(f_8=10\), zero first reflected seed, actual \(\dim L_6=7\), and seed-supported \(P=E_8^\perp=L_6\). If its quadratic seed has at least fifteen distinct numerical labels, this chart is impossible.

The [high seed count](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md) allows only sixteen or seventeen physical seed sites, and the [sixteen-site closure](../erk16-real-rank-seven-seed-only-sixteen-closed/README.md) already excludes sixteen. At seventeen, the [nonlocalized square and empty-uniform closures](../erk16-real-rank-seven-seventeen-empty-uniform-closed/README.md) and [complete uniform-fifth closure](../erk16-real-rank-seven-seventeen-uniform-positive-excluded/README.md) leave only a genuine localized nonuniform direction in the actual fifth trace. This note removes that configuration. Its proof uses the ten-offseed-slot scalar and dimension argument of the sixteen-site packets on an exact **graded array of actual taps**, without claiming that a twenty-five-stage collapsed tableau has order sixteen.

## 1. Prove a supported opposite pair, with fifteen other distinct physical seed clocks

Use \(C=\operatorname{diag}(\mathbf c)\), \(N=A^{\mathsf T}\), \(\mathbf d\) for the original quadratic seed, and \(D_j=\mathbf d\,\mathbb R[X]_{\le j-1}(\mathbf c)\). For the localized reverse row, the [actual early surplus](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands) supplies a nonzero \(\mathbf h\in L_\tau\subset L_4\), \(\tau\le4\), supported on a single seed clock \(\xi\). We have \(L_5=D_5+\mathbb R\mathbf h\) and \(P=D_6+\mathbb R\mathbf h\). The original degree-ten budget makes \(\mathbf h\) annihilate \(E_{10}\).

Take a true \(\mathbf w\in F_5\) with a genuine nonuniform fifth seed trace. On seed sites it is an ordinary polynomial \(Q\) of degree at most five plus \(\alpha\mathbf h/\mathbf d\) with \(\alpha\ne0\). The fibre at \(\xi\) has at most three physical seed sites. The actual rows \(1,\mathbf w,\mathbf w^{\odot2}\) have grades zero, five, ten, so grouping the three zero pairings by the numerical \(\mathbf w\)-value proves that the \(\mathbf h\)-total on each such group is zero. An all-equal triple would force a nonzero constant \(\mathbf h/\mathbf d\) on all three, giving zero signed \(\mathbf d\)-pool at \(\xi\); the other fourteen singleton pools would vanish by actual degree-thirteen \(\mathbf d\)-moments. Thus the nonzero support is an opposite pair \(p,q\) with equal \(\mathbf w\)-values, equal normalized \(\mathbf h/\mathbf d\), and \(d_p+d_q=0\). This is the opposite-pair proof of the [earlier original right-port packet](../erk16-real-rank-seven-seventeen-opposite-pair-right-ports/README.md#1-the-localized-row-is-a-literal-opposite-pair); it did not need the full uniform fifth subspace to be zero.

Choose \(p<q\) in original physical time, and scale the direction to \(\mathbf h=h_p(\mathbf e_p-\mathbf e_q)\) with \(h_p\ne0\). Two consequences are stronger than a coincident numerical clock:
* Every original \(E_{10}\) vector has equal \(p,q\) components, because it is annihilated by this true \(\mathbf h\).
* \(N\mathbf h\in L_{\tau+1}\subset L_5\) is seed-supported, hence the two original physical rows \(p,q\) agree on **each original offseed column**. Their normalized \(N\mathbf h/\mathbf d\) reads are equal by the true \(L_5\) band. At the later physical copy \(q\), the reverse read of the supported input is zero by strictness; at the earlier copy it is \(h_q a_{qp}\). Therefore \(a_{qp}=0\). The opposite direct edge and both self-taps are already zero.

Now remove both seed copies from the signed measure \(\mathbf d\). This does not change any of its polynomial moments because their signed entries cancel at the common clock. The fifteen remaining physical seed sites, called **protected seed sites** below, have at least fourteen distinct numerical clocks. If at most fourteen remained, the signed moments through thirteen would force every signed clock pool zero, impossible because fifteen sites on at least fourteen clocks have a singleton with nonzero \(d_i\). Thus these fifteen sites have fifteen distinct numerical clocks. A third copy at \(\xi\), if present, remains a protected seed and is not identified with the pair slot.

## 2. The forward graded array preserves the original ranks, products and chronology

Let \(R\) delete the later coordinate \(q\) and \(S\) duplicate the earlier coordinate \(p\) into the original slot \(q\). Then \(RS=I\), and \(SR=I\) on each genuine \(E_j\) for \(j\le10\). Put
\[
                  \widehat A=R A S,\qquad
                  \widehat{\mathbf c}=R\mathbf c,\qquad
                  \widehat{\mathbf b}=S^{\mathsf T}\mathbf b,
                  \qquad
                  \widehat E_j=R E_j,\quad \widehat F_j=R F_j .
\tag{1}
\]
The slot at \(p\) represents the pair, with ordinary coefficient \(B=b_p+b_q\). All other coordinate weights are unchanged. The ten effective offseed slots consist of the nine original offseed rows and this one pair slot. In that effective physical order \(\widehat A\) is strictly causal: a retained row reads the sum of the two original pair inputs when it reads the pair slot, and the slot's row is the earlier original row. A row at or before \(p\) could read neither copy. Ordinary output moments through degree fifteen are unchanged since the two clocks are equal. The literal origin remains first (represented by the earlier copy if in the pair), and the literal terminal remains the original last living offseed row at one, never a removed seed copy.

For \(v\in E_j,\ j\le10\), one has \(\widehat A Rv=RAv\) using \(SRv=v\). Coordinate deletion commutes with coordinatewise products and clock marks; in particular the actual advancing and marking inclusions into \(\widehat F_6,\widehat F_7,\widehat F_8\) are unchanged. Scalar polynomial evaluations fold exactly, and every true original forward primitive discrepancy for input degree at most seven folds to the corresponding discrepancy of \(\widehat A\) in the same genuine pure grade. The ranks \(f_5,f_6,f_7,f_8\) are **the original ranks**, with \(5\le f_5<f_6<f_7<f_8=10\), \(f_6\le7,\ f_7\le8\), using the original strict growth and literal terminal cap. Any invariant subspace of a folded pure grade used in the ten-slot arguments pulls back under \(S\) to an **actual original invariant pure subspace** of the same rank. The paid original forward invariant outgoing gain of three at \(F_5\to F_6\) then applies without a surrogate order hypothesis.

For true vectors of the required grades, ordinary weighted pairings are also exact:
\[
      \sum_i b_i v_i u_i
           =\sum_{\text{slots }i}\widehat b_i(Rv)_i(Ru)_i
         \qquad(v,u\in E_{10}).
\tag{2}
\]
Thus in particular the original paid \(E_7\)-versus-\(F_8\) zero pairings transfer. Every effective living offseed slot is quiet through \(\widehat F_7\). At a retained original offseed site this follows from \(\mathbf b\odot F_7\subset P\). At the pair slot, sum the two actual weighted reads in \(P\): the row \(\mathbf d\) and the local row both have zero pair sum, and the two \(F_7\) values agree. Thus \(B\) times that common pure value is zero. If \(B=0\) the slot is silent, regardless of either individual \(b_p,b_q\); if the effective silent-axis span or a part of it belongs to a folded pure space by dimension, its inverse under \(S\) belongs to the original pure space and really pays its \(\widehat A\)-advance. In particular the silent pair basis is the actual vector \(\mathbf e_p+\mathbf e_q\) in any grade in which it is earned, not an assumed zero offdiag tap.

The full ordinary restriction of \(\widehat E_7\) to the protected seeds is exactly evaluation of polynomials of degree at most seven. Indeed \(P+CP\subset E_7^\perp\) contains \(\mathbf d\,\mathbb R[X]_{\le6}(\mathbf c)\); in these pairings the two opposite entries cancel because the original \(E_7\) values agree. This gives seven independent constraints on the fifteen protected sites. The eight scalar powers through degree seven fill the resulting dimension. Comparing their actual later marks on fifteen distinct labels gives degree-at-most-\(j\) protected traces for \(\widehat F_j\) when \(j=5,6,7\). The protected fifth trace is nonzero: the already earned positive uniform subspace of the original fifth trace contains a nonzero polynomial of degree at most five, which cannot vanish at all fifteen protected clocks.

## 3. Exact scalar moments and both meanings of a reverse slot

For a true uniform protected trace \(J\in\widehat F_7|_{\rm protected}\), take an original lift \(w\in F_7\). On protected sites the true weighted fit from \(\mathbf b\odot w\in P=D_6+\mathbb R\mathbf h\) is precisely \(b_iJ(c_i)=d_iP_0(c_i)\), with \(\deg P_0\le5\); the local row is gone there. If the true seventh traces include \(J,XJ,\ldots,X^vJ\), their corresponding fits on those same sites are consecutive scalar marks of this row. Comparing on fifteen labels gives \(\deg P_0\le5-v\). The signed moments on protected sites through thirteen then pay
\[
       \int_0^1 J(X)Q(X)\,dX
            =\sum_{\text{living effective offseed }i}
                    \widehat b_iJ(\widehat c_i)Q(\widehat c_i)
\tag{3}
\]
for \(\deg Q\le8+v\) when the ordinary degree is at most fifteen. This is the exact localized fit budget of all the ten-slot arguments, with no residual term on the protected clock set. It counts numerical repeats by their actual signed pools and distinguishes physical slot chronology when needed.

Here is the reverse input statement actually used. Suppose \(G\) is scalar of degree at most six and its ordinary weighted input on the protected sites equals \(\mathbf d\,P_1(\mathbf c)\) there with \(\deg P_1\le4\). Make the **full original** row \(\boldsymbol\rho=\mathbf d\,P_1(\mathbf c)\in D_5\subset L_5\); it includes both original signed pair entries. The true
\[
         N\bigl(\mathbf b\odot G(\mathbf c)\bigr)
                      -\mathbf b\odot\left(\int_{c_i}^{1} G\right)_i
\]
belongs to \(L_6=P\), and \(N\boldsymbol\rho\in P\). Every row in \(P\) is zero at the retained original offseed sites and has **zero sum** on the two original pair coordinates. Set \(\boldsymbol\ell=\mathbf b\odot G(\mathbf c)-\boldsymbol\rho\). This row is supported within the pair and the original offseed set. The pair contribution from \(\boldsymbol\rho\) sums to zero, so \(S^{\mathsf T}\boldsymbol\ell\) is the effective ordinary weighted input on the ten offseed slots, zero on the protected sites.

At a retained original offseed column \(i\), \(S^{\mathsf T}N\boldsymbol\ell\) coincides with \(\widehat A^{\mathsf T} S^{\mathsf T}\boldsymbol\ell\), because the two pair row reads from that specific offseed column agree. If an original offseed index lies between the two copies, strictness makes its read in the earlier copy zero and their equality makes the later read zero too. At the effective pair column, \(S^{\mathsf T}N\boldsymbol\ell\) is the **sum** of the two original reflected column values. Its pairing with any retained offseed input is therefore the actual sum of its two pair taps, and its own pair-to-pair reads vanish as shown in Section 1. This is also the corresponding \(\widehat A^{\mathsf T}\) value. We conclude that at every effective offseed slot
\[
 \left[\widehat A^{\mathsf T}
       \left((\widehat b_iG(\widehat c_i))_{i\ {\rm offseed}},0_{\rm protected}\right)\right]_j
                  =\widehat b_j\int_{\widehat c_j}^{1} G(X)\,dX .
\tag{4}
\]
Equation (4) does **not** assert that the full reverse flag or the reverse primitive on a protected seed column commutes with the folding. In particular the earlier row defines forward chronology, while actual **addition** of the two reverse columns is needed to prove the reflected equality. The effective strict order then pays every masked last or penultimate stop of the ten-slot arguments, including when the receiving slot is the pair, and only at a nonzero \(\widehat b_j\) as required.

## 4. Audit the complete ten-offseed-slot proof on these data

The following is a transfer of a finite proof chain using (1)–(4), not an application of a theorem assuming a new order-sixteen tableau. Its ingredients are all already present: the original pure ranks, strict effective chronology and literal endpoints, nonzero \(T_5\) with protected polynomial degree at most five, full ordinary protected \(T_7\) of degree at most seven, ten effective offseed slots with quiet living pure rows, (3) with the actual grade-dependent fit bounds, (4) for paid degree-six scalar inputs, and (2) for the paired grade-eight errors.

1. The [saturation exclusion](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md) uses the actual \(T_7\) endpoint Gram and reproducing space, the original rank growth, all right masks whose fits are in \(D_5\) up to a possible local direction, and the \(h=4\) moving case's \(F_8\) errors and \(E_7\) probes. Here the protected polynomial coefficient has the exact localized degree limit and no protected local direction, so each right mask satisfies (4). The silent-axis count is precisely ten minus the effective living count. At \(h=4\), the proposed \(f_6=6\) would make the rank-four kernel invariant. It pulls back to the original \(F_5\), where the paid outgoing gain of three forces \(f_6\ge7\). The last mixed-mask argument uses true \(F_8\)-versus-\(E_7\) pairing (2), with the literal silent origin handled by its original \(X\)-mask. It gives \(t_7\le h-2\), and the full silent-axis kernel at \(f_7=8\), on these effective data.
2. The [quadratic-residue reduction](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md) uses \(T_5,T_6,T_7\) as genuine clock-marked polynomial restrictions, the same \(F_5\to F_6\) invariant gain, genuine \(F_6\) lifts and \(F_7\)-quiet advances, and its only higher paired quintic mask in \(F_8\) against \(E_7\). Each degree-six reflected moment and each weighted moment used there has (3) or (4) from its actual seventh marks. Thus it gives the actual \(f_5=5,f_6=6\) rank-two fifth trace and living count \(h=6\) or \(7\); no subsequent grade rank or reverse surplus is imported.
3. The [seventh-rank-eight seven-live exclusion](../erk16-real-rank-seven-sixteen-seven-live-rank-two-excluded/README.md) is a scalar reproducing and commutator proof using the genuine \(T_7\) moment rule, original endpoint, and the paid stopped left and right moments. Its smaller generator is in the **true** \(T_7\), so its degree-at-most-six right masks have genuine protected fits within the degree-four cap and (4) applies, also to the actual last unmasked retained slot.
4. The [three reflected tests and chart census](../erk16-real-rank-seven-sixteen-reflected-three-stop-census/README.md) uses the first three true seventh marks of the cyclic generator, the same literal quiet axes, and the true last and penultimate unmasked slots. Its scalar factors \((1-X)J,\ X(1-X)J,\ (1-X)(X-\beta)J\) all have the required protected fits, so (4) proves the stops individually even when a paired slot is one of the receivers. Physical unit or zero repeats are handled by the actual slot masks, not merged a second time.
5. Finally the [last two all-distinct exclusions](../erk16-real-rank-seven-seed-only-sixteen-closed/README.md) use the actual degree-six forward masks through \(F_7\), the same three right masks, and the paid scalar hull moment identities. They add no graded assumptions past those already paid. Their finite low-degree, rational endpoint, and quartic certificates depend only on the resulting exact stopped scalar primitives and hull, so they exclude the two remaining effective arrays verbatim.

In particular, the latest grade consumed in these arguments is \(F_8\) with an \(E_7\) probe; (1) and (2) are exact through original \(E_{10}\). All rank and invariant-gain calls use the **original** paid pure spaces or their isomorphic projections. No equality of order conditions above the folding horizon, no change in original early reverse rank, and no new modular specialization are assumed.

This closes the final high seed-supported rank-seven case. The low numerical-label cases, offseed-supported cases, other original rank profiles, and the question of a new unrestricted real stage bound remain separate.
