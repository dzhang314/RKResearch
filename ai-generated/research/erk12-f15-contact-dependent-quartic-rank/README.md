# Two genuinely independent safe quartic payments on the dependent contact

On the verified [dependent nineteen-stage order-eleven contact](../erk12-f15-contact-dependent-nineteen-eleven), the actual safe size-seven inputs give **two, not one**, independent fourth-mark conditions for order twelve. The two are geometrically independent on the local order-eleven manifold through the certified real point. This is a rank and exact reduction result, not a zero of the two new conditions or an order-twelve tableau.

## 1. Original fourth covariance and the two actual safe source directions

Keep the original notation \(p_t,f_t,L_t,N_4,\epsilon_{12},\epsilon_{13}\), writing explicitly \(N_4=(X-a)(X-b)(X-w)(X-1)\) for the monic polynomial on the four literal raw clocks (not the raw matrix \(N\)). The raw cardinal interpolation of \(T^4\) is \(T^4-N_4\) because \(T=1-X\) and \(T^4\) is monic. Therefore
\[
           \lambda T^4V(L)=I((T^4-N_4)L)
              =\widehat I((T^4-N_4)L).
\]
The last equality uses degree at most eleven, before any higher-order assumption. In the fourth covariance, the degree-twelve coefficients of \(T^4I_Xp_t\) and \(T^5p_t/5\) are \(p_{t,7}/8-4p_{t,8}/9\) and \(p_{t,8}-p_{t,7}/5\), respectively; the degree-thirteen coefficients are \(p_{t,8}/9\) and \(-p_{t,8}/5\). The ordinary integrated primitive terms cancel. The literal elementary-weight identity is thus
\[
 b^{\mathsf T}T^4 A\Phi_t-\tfrac15 b^{\mathsf T}T^5\Phi_t
   =d_4 f_t-\widehat I(N_4L_t)
    +\epsilon_{12}(13p_{t,7}/40-13p_{t,8}/9)+14\epsilon_{13}p_{t,8}/45. \tag{1}
\]
Every term comes from original stage profiles and marks; the largest grade is twelve exactly when \(|t|=7\).

For the 28 safe size-seven inputs, the actual \(f_t\) and the two top scalar coefficients vanish. The degree-five decoder residual on these inputs is an actual combination of \(K_5,K_5X\), of rank two, not merely an upper bound from counting monomials. The six already-paid lower scalar moments give \(\widehat I(N_4L)=0\) on the two lower columns. Hence the exact necessary-and-sufficient conditions for this entire original safe family are
\[
                      Q_0=\widehat I(N_4L_0)=0,\qquad
                      Q_1=\widehat I(N_4L_1)=0.               \tag{2}
\]
The old \(w\) tap cannot alter either of these, since \(N_4 C_w\) vanishes on every actual weighted scalar site, including both physical rows at \(w\). The \(e,z\) corrections remain in (2).

For a mixed size-seven input, write \(p_8=[X^8]p_t\), \(p_{t,7}=\ell_7p_8\) and \(f_t=-p_8v\) on the nonterminal raw sites. If (2) holds, the remaining mixed fourth covariance is \(-p_8 Q_{\mathrm{mix}}\), where
\[
 Q_{\mathrm{mix}}=
 \widehat I(N_4(L_3+kL_2))+d_4v
 -\epsilon_{12}(13\ell_7/40-13/9)-14\epsilon_{13}/45,
 \qquad k=\ell_7-[X^4]K_5 .                                  \tag{3}
\]
For this conclusion the two lower columns were already paid; the actual high combination is \(r_3+k r_2\) modulo \(r_0,r_1\). At least one such \(p_8\) is nonzero; the independent physical audit uses all 20 mixed size-seven trees. In particular (3) is a separate conditional mixed gate, not another linear combination of the 28 safe results.

## 2. Local geometric independence of the safe conditions

The seven exact equations defining the verified order-eleven family have an invertible physical pivot in \((s_0,b,x_0,w,h,e,z)\) at the certified point. Thus they locally express these variables as functions of \((a,y_0,\theta)\). The derivatives in rank.py are the actual Schur derivatives on that manifold: if \(F=0\) denotes these seven equations and \(P\) the stated pivot, for each scalar test \(Q\) the derivative is
\[
               \partial_{\rm free}Q
                    -(\partial_P Q)(\partial_P F)^{-1}\partial_{\rm free}F .
\]
The calculation uses interval automatic differentiation and solves the guarded interval \(7\times7\) pivot; no finite-difference rank criterion is used. All three \(2\times2\) minors of the two rows \(Q_0,Q_1\) are separated from zero. In free coordinate order \((a,y_0,\theta)\) they are approximately \(2.50059144\cdot10^{-11}, -2.66587823\cdot10^{-13}, 1.68287493\cdot10^{-13}\). Thus neither safe condition is locally a consequence of the seven earned equations or of just the other safe condition.

Moreover each of \(Q_{\mathrm{mix}}\), the true next \(\nu V(L_2)\) read, the true \(H_a(L_1)\) read and the true mixed \(H_a\) read gives a nonzero three-by-three minor in combination with the two safe rows. These are local rank statements at the order-eleven point; they do not assert simultaneous real zeros or the independence of more than three conditions.

## 3. The remaining six gates have literal rooted meaning

Within this guarded family, its seven equations plus the three quartic gates (2)–(3) and the three further higher gates
\[
 \nu V(L_2)^{a,b}=0,\quad H_a(L_1)=0,\quad
 H_a(L_3+k L_2)+v_a(\ell_7/8-[X^8]K_9/9)=0
\]
are sufficient for ordinary order twelve. Here the three higher gates are exactly the remaining entries inspected by the original construction, not proxies. Necessity near the anchor follows from the actual safe size-seven rank and nonzero mixed degree-eight direction: the safe size-eight bush's two successive unaries and \(d_1\) force the first higher gate, and the true third covariance through size eight forces \(f_t=-[X^8]p_t v\) since \(d_3v=-13\epsilon_{12}/36\ne0\). The latter normalization on the original size-seven unaries gives the two new \(H_a\) equations (the earlier high \(H_a(L_0)\) was already paid).

For sufficiency, the two \(H_a\) tests give that same size-eight normalization: all such original unary profiles already lie on the \(v\) line by the paid \(\nu\) and \(w\) conditions, and their first coordinate determines the scalar. The other mixed size-eight trees are a single root leaf on the size-seven unary of a size-six child; \((C-a)v=K\) gives the normalization on them too. So \(d_3\) is now correct through size eight. The new \(\nu V(L_2)=0\) extends the true \(\nu f_t^{a,b}=0\) through size nine. For the unary case of that grade, the high \(L_3\) coefficient in the source is \(p_{t,8}\); all prior \(\nu\) reads now vanish and the paid mixed equation fixes the \(L_3\) value. For a size-nine tree with one size-seven child and a root leaf the assertion follows by one actual clock multiplication of a normalized size-eight unary. For one size-six child and other children of total size two the two powers of the clock use \([X^7]p=\ell_7[X^8]p\) on its size-seven unary and \((C-a)v=K\). These exhaust the non-safe size-nine inputs. Thus the original \(w\) remains quiet through ten, and \(d_1,d_2\) pay the extra grades. Equations (1)–(3) pay the entire new fourth grade. The fifth mark is needed only on true size-six inputs: their original discrepancy vanishes, their scalar primitive terms have degree at most eleven, and the original six low moments already pay \(\lambda T^5 V(L)=\widehat I(T^5L)\). The same smaller-base rooted induction now exhausts every true tree of total order at most twelve. This statement describes what would be sufficient at new zeros; the existing literal exact tableau remains order eleven.

## Replay

Python 3, python-flint and the pinned exact-order-eleven contact. Set RK_RESEARCH_DIR to the canonical ai-generated/research when replaying out of tree.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B rank.py | cmp - rank.log
    python3 -B words.py | cmp - words.log

The two literal tree recursions in words.py use the original matrix and weights to reconstruct all four high quartic reads independently of their polynomial integral form. They check (1) on every safe and mixed size-seven input and verify the actual two-source rank and the mixed normalization behind (2)–(3).
