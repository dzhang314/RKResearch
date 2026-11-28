# 2026-11-28: D/S (2,1), rear sees the D at the front physical endpoint

Fix the all-dirty strict ten-stage SDIRK8 setup with exactly eight distinct clocks over a characteristic-zero field. Orient D at the front and S at the rear, with centered endpoints \(a=-h,b=h\), \(h=m-1\ne0\), and the other doubled clock \(d\). The front triple sees both D; the rear triple sees one D and two S. **This packet excludes the nine true phase pairs where that single rear D is \(a\).** It does not infer anything from the different case where the single rear D is \(d\). See [previous D/S (2,2)](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-two/README.md) and [oriented (1,2)](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-one-two/README.md).

## Genuine readout from the repeated visible label

On the front, let \(x\) be the actual S and let \(g_d,g_x\) be the measured front residuals there and at the other D. In the rear, let \(e\) be the visible D, \(y\) the other S besides \(b\), and \(r_e,g_y^*\) their actual defects in the mirror-normalized orientation. Within this packet \(e=a\), but the equations work for either choice. The front D phase uses offset \(d-a\), and the rear D phase uses offset \(b-e\); the actual arithmetic/S shifts and their true ratios are those in the earlier [phase-role table](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-two/README.md). In each orientation A2 means the other designated D read is second, A3 means it is third; a star allows both literal orders and gives the same two measured defect values. A reflected S can actually have centered coordinate zero and is not discarded for that reason.

Let \(f=F/B\) be the degree-at-most-one interpolation of \(L_3/L_4\) at \(a,d\). Neither its slope nor its intercept is assumed nonzero. With \(D=(t-a)(t-d)\), \(q=L_3-fL_4\), set \(N=q/D\); the true S readings have nonzero \(N\) and \(M\). The common visible D pair fixes
\[
                 J=B\lambda=-L_4(e)/(g_e r_e).
\]
For \(e=a\), \(g_e=1/2\). The other doubled label \(k\) has one unseen companion, whose actual defect is \(-\lambda L_4(k)/(Jg_k)\). The two copies differ at both D. These product guards are true without assuming where the unseen copy occurs or whether the grouped pure mass cancels.

The two genuine rear S reads give the exact at-most-linear \(\bar M=\lambda M\), with \(\bar M(b)=2N(b)\) and \(\bar M(y)=N(y)/g_y^*\). Their distinct actual labels make interpolation valid even at slope zero. The measured front S supplies the affine equation \(g_x\bar M(x)-N(x)\lambda=0\). Its true pivot \(N(x)\ne0\) is justified by all-dirty rather than a rank assumption. The quadratic \(\bar A=\lambda A_2\) is the fit through \(a,d,x\) of each front U value, \(\lambda L_4(t)/g_t-Jg_t\). The visible rear D U is automatically satisfied by the same product \(J\), no extra condition there. The two genuine rear S U reads and the [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) with \(\bar D_3=D\bar M+f\bar A\) are necessary. No fourth is used.

The checker audits all denominators and strips only true units, including \(\lambda r_e-g_e\), the other D pair difference, genuinely distinct labels, and all three S graph values. It computes necessary exact \(h\) equations by projecting the resulting three polynomials in \(d\). A row already in \(h\) is retained as a necessary equation itself. No vacuous resultant of two degree-zero polynomials is used, and genuine leading degree loss is not discarded. For the nine phases, the lists of degrees of retained irreducible \(h\) factors (counting the shown multiplicities) are:

| Front, rear | Exact \(h\)-degree census |
|---|---|
| A2, A2 | 46 |
| A2, A3 | 2, 4, 25 |
| A2, star | 31 |
| A3, A2 | 3, 4, 8, 12, 24, 39, 46 |
| A3, A3 | 2, 4, 12, 12, 18, 24, 25 |
| A3, star | 3, 4, 5, 12, 24, 31, 33 |
| star, A2 | unit gcd |
| star, A3 | 1, 2, 15, each multiplicity two |
| star, star | unit gcd |

## Exact coefficient fields, including guard losses

For a retained exact irreducible \(h\) factor, use either a direct exact d gcd, or one simple good place of that factor for an upper bound on the degree of the exact common d polynomial. The checker takes integer primitive rows before reduction; at least one row keeps its full nominal d degree. Consequently all potential d roots and the monic exact common polynomial are integral at that place. Its degree can only be no larger than the residue gcd. If the bound is one, an exact forbidden line must then be checked, not guessed from a modular guard. A linear guard or a linear subresultant produces a candidate \(a(h)d+b(h)\). In the actual number field the slope is verified nonzero, and homogeneous polynomial remainders prove exact divisibility of all three original scalar rows and of the chosen true guard. There is no unproved specialization rule for a subresultant. In the small degenerate fields, the exact original d gcd is computed and all powers of genuine guards are removed there; the tested result is always a unit. Thus the method excludes all extensions of every retained characteristic-zero field rather than just residue-field receipts.

Run **`python check_visible_a.py`** with SymPy 1.14 and Python-FLINT 0.8. `phase_core.py` is a shared checker, but this packet freezes and asserts only the \(e=a\) coverage. The finite elimination and rooted-order transfer are exact source mathematics. The unrestricted SDIRK8 interval is unchanged.
