# Real DIRK14 width 19, core-free M₅: exclude the one-core and rank-three branches

Use **only** the real, terminal-one, full-E₁₁ C(2), reverse core-free M₅ chart in the [cubic-hiding proof](../dirk14-m5-corefree-cubic-hiding/README.md) and its [numerical closure companion](../dirk14-m5-corefree-local-grade-nine-refund/README.md). In particular the actual ranks are \(14,15,17,18,19\) at grades 7 to 11. The real width-19 tableaux in this chart must have
\[
                 z=\dim U_f=2,\qquad f_4=2,\qquad f_5=4.
\]
This excludes all \(z=1\), all \(f_4=3\) and all \(f_5=3\) **within this chart**. It does not exclude the last displayed case or another width-19 rank shape. The unrestricted real interval remains 19–21.

The already proved grade-three reduction is literal: \(h=Ac^2-c^3/3\ne0\), \(b_i h_i=q_i h_i=0\), and every physical dirty axis belongs to \(U_f\). Thus \(hw=0\) pointwise by ordinary Euclidean orthogonality of the complement head \(w\), not by requesting any scalar component of actual \(E_9\). Keep \(G=xD\), the fixed degree-seven anchored terminal polynomial, and use \(e_s=G(c)+u_s+wS(c)\), \(\deg S\le5-z\). The maximum head-count lower bound used here is \(m\ge11-z\). The ordinary endpoint-anchored model is evaluated at the literal zero first row. All geometric operations and chronology below are real. Replay reduces only fixed determinantal polynomials over the Lobatto splitting field.

## 1. An expanded clean quartic gate

Let a true \(E_4\) contrast have a nonzero scalar model \(R\) of degree at most four and be supported on clean rows at at most five numerical labels, with values \(R(c)\) there. Then such a contrast is impossible.

Indeed \(q\) kills its first five clock shifts (degrees zero through four), since they are genuine through \(E_8\). Vandermonde and the full \(B_{12}\) trace show that \(q_i=0\) on each physical supported row. At an internal clean row there, \(b_i\ne0\): otherwise the local \(q_i=b_i=0\) result would place \(e_i\) in \(U_f\), contradicting cleanliness. At least four supported labels are necessary, since multiplying by a hull of degree at most three would give a true grade-seven zero input with nonzero scalar model, contrary to the anchored positive scalar moments.

If at least three supported labels are proper, apply the \(q\)-zero clean cardinal gate. Otherwise the four active labels are the physical endpoints and precisely two proper clocks. The two-proper + terminal six-read gate in the cubic-hiding proof applies to this model \(R\) without any divisor assumption: it needs just the fixed nodes, the true grade-four contrast and the literal terminal zero diagonal. Explicitly, the first two proper diagonals are refunded by the grade-seven and grade-eight commutators, respectively (the latter's \(L_6+L_7\) scalar coefficient is killed at the previous proper row). The third diagonal is true terminal and already zero. The three highest primitive multipliers share exactly one scalar leak; all six reads are the same fixed nonzero determinant, including when the coefficient of \(x^4\) is zero. Those determinants are already independently replayed by the companion.

## 2. Grade-four rank three is impossible

For either \(z=1\) or \(z=2\), the backward band forces
\(F_4=U_f+w\mathcal P_{2-z}\) when \(f_4=3\). The entire local core and \(w\) are true grade four. Local products \(u_1u_2\) and \(uw\) are genuine localized terminal-zero \(F_8\) and hence are back in \(U_f\) by the companion's grade-eight refund. Consequently the core is a coordinatewise algebra with literal class masks (interpolate nonzero \((c,U_f)\) amplitudes on each clock separately using zero constant term). For each such mask \(H\), the local product \(Hw\in U_f\) has zero pairing with \(w\), so its real squared norm is zero. Thus \(w=0\) on every mask. The genuine square \(w^2\) is in the terminal-zero \(F_8\) strip and has zero core part, because it and the head are zero on all mask classes.

If \(z=2\), obtain \(w=P(c)\) on its actual support with \(\deg P\le4\). If \(z=1\), the three true products \(w^2,Cw^2,C^2w^2\) all cost at most eight, by \(w,Cw\in F_4\). Their head coefficients in \(w\mathcal P_5\) compare by true shifts across at least ten head labels. This lowers \(\deg P\) to at most three. In either case on all head labels the terminal relation gives \(G+SP=0\), a polynomial of degree at most seven vanishing on at least nine distinct sites, so it is an identity. Thus \(P\mid G\), and degree seven of \(SP\) forces \(\deg P=3\) for \(z=1\) and \(4\) for \(z=2\). The genuine grade-four contrast \(P(c)-w\) minus its literal mask values is clean and supported on at most five labels. Section 1 excludes it without using \(E_9\).

## 3. The hidden one-core case transfers both physical two-cut decoders

Now take \(z=1,f_4=2\). The core is the single actual \(h\)-dirty axis. At the first distinct nonzero clock after the \(h\) clock, the genuine \(Ah\) has a nonzero value outside that core: on all preceding proper rows at the first clock, C(2) fixes \(h\) to the same nonzero amplitude; the two true scalar equations on the new row force the total tap to that clock nonzero. This is exactly the early row calculation in §4 of the cubic-hiding packet and does not require \(f_5=3\). Subtract the \(h\) component of \(Ah\) and choose the common scale to get \(v=wL_f(c)\in F_4\), with \(L_f=1\) or \(x-\sigma\); \(L_f\) is the **forward** linear factor, not the actual reverse cubic's factor. The genuine square is \(v^2=wP_5(c)\), \(\deg P_5\le5\), by the \(F_8\) strip, \(hw=0\) and the single literal mask. Therefore
\[
 L_f^2G+S P_5=0
\]
on all head labels, including any active forward pole before any division. It is an identity because its degree is at most nine and there are at least ten head labels.

Every globally polynomial fit fork exits via §1:
- If \(L_f=1\) and \(\deg P_5\le4\), then \(v=P_5\) on head support with \(P_5\mid G\) and \(\deg P_5\ge3\).
- If \(L_f=x-\sigma\) and \(L_f^2\mid P_5\), then \(v=L_f P_0\) everywhere on head support with \(P_0=P_5/L_f^2\mid G\), \(\deg P_0=3\), including at an active pole.
- If \(L_f\mid P_5\) to order exactly one, but no active pole is present, then \(v=P_0=P_5/L_f\) on head support with \(P_0\mid G\), \(\deg P_0=4\), after canceling the other \(L_f\) in \(S\).

In each item subtract \(v\) from the fitting polynomial's evaluations, and clear its literal \(h\)-mask entry (genuine grade three). This is a true grade-four clean contrast supported only at the terminal and the roots of \(G\) not killed by the fitted polynomial. There are at most five such labels as listed, even when a factor \(L_f\) is not a root of \(G\). No grade-nine clean refund is used.

The remaining cases are constant \(L_f\) with \(P_5\) quintic, affine \(L_f\) coprime with \(P_5\), or a genuine active simple forward pole. In the affine cases degree forces \(\deg P_5=5,\deg S=4\). If coprime, \(L_f^2\mid S\) and \(P_5\mid G\), with no active pole. If an active simple pole is present, \(S(\sigma)=0\) and then \(G(\sigma)=0\) by the actual terminal relation at its unmasked head row. Writing \(P_5=L_f P_0,S=L_f S_0\) gives \(G+S_0P_0=0\), \(P_0(\sigma)\ne0\), so again \(P_5\mid G\). The conjugate rank shape on the reverse side was not used here.

Make the true grade-five clean contrast \(\Theta=P_5(c)-L_f(c)v\) with its literal \(h\)-mask cleared. It has exactly the three possible supported labels from its model \(P_5\mid G\): suppressing one of those would give a paid zero profile after at most two shifts. If \(P_5(0)=0\), \(\Theta\) starts at an actual proper clean row. Its grade-seven commutator forces zero diagonal, whereas the exact true primitive of \(C\Theta\) there requires \(J[xP_5](a)=0\). All relevant divisor contacts are covered by the 720 exact [fixed contact tests](../dirk14-m4-invariant-fourth-corefree-active-zero/README.md). Hence \(P_5\) is a quintic divisor of \(D\), missing one fixed root \(a\), and the clean contrast is supported just at \(0,a,1\). Its true moments and \(q\)-moments give exactly the three Lobatto physical weights and \(q=0\) there. The nonzero fixed contacts of \(A(C\Theta)\) at all six proper clean clocks (the [36 quintic contacts](../dirk14-m4-rank-three-corefree-rational-head/README.md)) show that \(a\) is the chronologically first proper clean row and its diagonal nonzero. This uses the actual zero terminal column and no assumption on the numerical order of dirty clocks.

At an active simple pole, additionally the model \(P_0\) contrast \(P_0(c)-v\) after clearing \(h\) has support only on \(0,a,1,\sigma\), where it is constant on the unmasked pole block. Paid degree-seven shifts give \(q_{\rm pool}(\sigma)=0\); \((qw)_{\rm pool}(\sigma)\ne0\) by (1) of the cubic-hiding proof and full local numerical trace \(1,w,U_f\). The actual \(q\)-values at the pole are thus two opposite nonzero reads on exactly two unmasked physical rows. As before the true grade-ten product of that contrast with \(w\) forces the **reverse** mark \(d=qL\) to vanish at this same pole, since \(d\) annihilates \(E_{10}\). It is only this actual product and full trace, not a description of \(E_9\), that pays the common-pole premise.

Now apply the literal [no-pole two-cut proof](../dirk14-m4-rank-three-corefree-one-core-no-pole-exclusion/README.md) or [active-pole two-cut proof](../dirk14-m4-rank-three-corefree-active-pole-exclusion/README.md) as appropriate. The transfer uses the following exact inputs, itemized to distinguish the double-gain positions:

1. The same \(F_6,F_7\) bands and canonical \(E_8=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_5(c)\). All forward cuts use the genuine grade-six \(C\Theta\) and its grade-eight commutator, whose scalar leak is only \(L_6+L_7\). The final chronological inputs are grade five with primitives through seven.
2. The same **numerical** \(B_{11},B_{12}\) from the companion, with \(\operatorname{Ann}B_{11}=\mathbb Rq\) and full \(B_{12}\). These pay the alternate \(q'\) moment counts and all actual physical trace counts. In particular \(q\) kills scalar powers through eleven and \(qw\) powers through eight. The transferred files call these spaces \(D_{11},D_{12}\); **neither needs to equal an actual low-grade stage space** in the present chart.
3. The same paid \(bw\in q\mathcal P_4\), \(bv\in M_4\subset q\mathcal P_2\), \(M_7^0=q\mathcal P_5\). In particular equality \(M_4=q\mathcal P_2\) in M₄ is used only to infer that polynomial cap. The genuine grade-six weighted reverse primitive gives the same physical row and no new residual.
4. The same signed two-row active pole (if any), the same \(h\)-singleton and first clean tap, the same support separation and fixed algebraic determinant data. The argument keeps both physical pole amplitudes and both individual signed \(b\)'s. No claim about actual \(E_9\), no \(f_5=3\) property, and no assumption of individual positive weights enters either decoder after this input setup.

Their fixed quartic/resultant conclusions therefore exclude all \(z=1\), also when \(f_5=4\).

## 4. The rank-three two-core decoder transfers

Take \(z=2,f_4=2,f_5=3\). The two-detector outgoing bound excludes invariant \(F_4\), giving the genuine \(F_5=F_4+C F_4\). The hidden \(h\in U_f\) is clock-local: if \(h,Ch\) spanned the two core directions at separate clocks, the nonzero head of \(F_4\) and its first shift would make \(f_5\ge4\). \(Ah\) is not a scalar multiple of \(h\) by the same exact first-new-clock calculation just used, which allows arbitrary amplitudes later at the cubic clock. If \(Ah\in U_f\), \(F_4=U_f\) would be invariant, contradiction. Thus its actual head coefficient is nonzero. The [exact cubic-line first-three chronology](../dirk14-m4-rank-three-fifth-ingress/README.md), §§2–4, uses only these local facts and the actual \(F_4,F_5\) spaces. Its third-diagonal and primitive constraints therefore transfer, not merely its two-clock scalar identity.

The sequence of earlier real proof packets discharges the remaining two-core branch, with the following exact E₉ payment audit:

- [Anchored quartic](../dirk14-m4-rank-three-corefree-anchored-quartic/README.md): replace its only use of actual \(E_9\) (the \(h w\) local refund) by the literal dirty axes and \(h w=0\). Everything else uses the actual square in \(F_8\) and the same terminal head count. The extra core clock \(\tau\) is erased by a paid \(C-\tau\) on the true grade-four contrast; no undeclared mask is erased.
- [Omitted clock](../dirk14-m4-rank-three-corefree-omitted-clock/README.md): uses actual \(M_6,M_7^0\), \(bv\in M_4\subset q\mathcal P_2\), \(d=qL\), \(\operatorname{Ann}E_{10}=\mathbb Rd\), canonical \(E_8\) and full numerical \(B_{12}\). Its local common-kernel and late compensation arguments distinguish signed physical \(q\) from pooled \(q\). The true grade-ten product constrains \(d\) regardless of E₉.
- [Head count](../dirk14-m4-rank-three-corefree-head-count/README.md): takes full numerical \(B_{12}\), \(\operatorname{Ann}B_{11}=\mathbb Rq\), true grade-seven annihilation and the just-extracted fixed contact. It does not replace the actual E₉ space by a clock closure.
- [Minimal prefix](../dirk14-m4-rank-three-corefree-minimal-prefix/README.md), [four-head pencil](../dirk14-m4-rank-three-corefree-four-head-pencil-exclusion/README.md), and [five earlier heads](../dirk14-m4-rank-three-corefree-exactly-five-heads/README.md): use the inherited true third-law and the actual grade-five contrasts, grade-seven forward primitives and canonical grade-eight leakage. The computations are at fixed algebraic roots, with no reduction of unknown chronological nodes.
- [Final two-cut quartic](../dirk14-m4-rank-three-corefree-two-core-exclusion/README.md): uses those five actual earlier labels in the paid forward cut and \(M_7^0=q\mathcal P_5\) for the weighted reverse cut. Its signed subtraction at the actual clean/hidden \(\tau\) blocks is unchanged. The already replayed characteristic-zero consequence of its split Sylvester tests excludes the branch.

This transfers the rank-three result in full. It leaves exactly the two-core \(f_4=2,f_5=4\) face under the chart's own low rank caps. That face does not follow from an invariant-\(F_4\) assertion in \(M_4\); in particular a localized grade-nine escape unrelated to the now-hidden cubic must still be paid there.

## Reproduction

    bash replay.sh
    sha256sum -c SHA256SUMS

The script reruns the dependency manifests and scalar certificates without writing to those packets. Transfer of the actual flags and chronology is the mathematical proof above; no end-to-end Lean width theorem is claimed.
