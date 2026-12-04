# A fourteen-mark, twenty-stage real DIRK of exact order twelve

On the [certified fourteen-mark geometry](../dirk14-fourteen-mark-real-rank-sixteen-order-eleven/README.md), there is an actual twenty-stage lower-triangular tableau of **exact order twelve**. It keeps all twenty abscissae, all output weights, all fourteen nonzero marked entries \(b_i f_i\), and every one of the original 200 stage profiles through size eight. In particular \(\dim V_8=16\), where \(V_n\) is the span of the true weight vectors of trees with at most \(n\) vertices. The gain is not a new best stage upper bound: it is an extra order on this signed branch while preserving the low-profile rank required for a possible order-fourteen construction. Different inlets already attained at least order twelve at the same width.

The defect and its next extension are \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\), \(\mathbf f=A\mathbf h\), as in the starting certificate. Write \(\ell^\top=\mathbf b^\top\operatorname{diag}(\mathbf f)\). Its scalar moment conditions and all admissible ordinary and once-marked moments through order fourteen on the size-eight profiles are inherited unchanged. Only rows 16–20 are altered below; no chronology or physical-stage identification is suppressed.

## Prescribe the second adjoint residual as an actual row

Let \(d_k^\top\coloneqq\mathbf b^\top(I-C)^k A-\mathbf b^\top(I-C)^{k+1}/(k+1)\). An order-twelve proof requires \(d_2\) to vanish on \(V_9\) and \(d_3\) on \(V_8\). It does **not** require \(d_2\) to vanish everywhere. The first two adjoint identities \(d_0=d_1=0\) are already global. Since the final clock is 1, these give \(a_{19,19}=(1-c_{19})/2\). The last two entries of \(d_2^\top\) are therefore \(b_{19}(1-c_{19})^3/6\) and 0. This suggests the particular row
\[
 \mathbf r^\top\coloneqq \frac{(1-c_{19})^2}{6f_{19}}\,
       \ell^\top(I-C).
 \tag{1}
\]
It has exactly these two entries. On every size-at-most-eight profile it vanishes by the paid marked moments. It also kills every non-unary product through size nine. Indeed a through-eight input times the one remaining scalar degree uses just \(fP_2\) moments there. Products of smaller factors have the scalar-plus-\(f\) polynomial model on all nonzero-weight stages, so their two marked moments follow from the existing scalar, \(f^2\), and \(f^3\) moment conditions. The two exceptional \(h\) entries are at zero-weight stages and contribute nothing.

The three values \(1-c_i\) at \(i=18,19,20\) are distinct, with nonzero weights. Choose coefficients on these last three rows whose weighted zeroth and first moments are 0 and whose weighted second moment is 1. Add their outer product with \(\mathbf r^\top-d_2^\top\), supported on columns 1–18 by the last-two-entry calculation. Then \(d_2^\top=\mathbf r^\top\) exactly, \(d_0=d_1=0\) remain exact, and the update is lower triangular. Both rows in the difference already kill \(V_7\), so the operation preserves every true stage profile through size eight. In particular the sixteen original columns and their first-sixteen-coordinate minor can still be used.

## Impose the two missing identities without disturbing earlier ones

We now need \(d_3^\top|_{V_8}=0\) and \(\mathbf r^\top A|_{V_8}=0\). On rows 16–20 the five rows
\[
  (b_i)_i,\quad (b_i(1-c_i))_i,\quad
  (b_i(1-c_i)^2)_i,\quad (b_i(1-c_i)^3)_i,\quad (r_i)_i
  \tag{2}
\]
have determinant in \((7.5520,7.5521)10^{-13}\). Thus two independent outer-product updates can act on the last two residuals while leaving the first three adjoint rows *globally* unchanged. For each residual take the negative of its values on the sixteen actual basis vectors, interpolate those by a unique row supported on columns 1–16, then multiply by its dual in (2). These changes are lower triangular even at row 16. The first residual \(d_3\) already annihilates \(V_7\) by the paid through-eight ordinary moments; the second does too because \(A V_7\subseteq V_8\) and \(\mathbf r^\top|_{V_8}=0\). The interpolated rows therefore vanish on \(V_7\). It follows that no size-at-most-eight profile changes, so the newly imposed identities refer to exactly the basis on which they were solved, not an obsolete candidate basis.

Every unary size-nine vector is \(A\boldsymbol\Phi_t\) with \(|t|=8\); every non-unary vector of that size is one of the products already killed by (1). Thus for the repaired *actual* tableau
\[
  d_0=d_1=0,\qquad d_2^\top=\mathbf r^\top,\qquad
  d_2^\top|_{V_9}=0,\qquad d_3^\top|_{V_8}=0 .
  \tag{3}
\]

To see ordinary order twelve, allow a scalar polynomial factor at the root, costing its degree in the order budget. If all the rooted-product factors have size at most seven, the true products integrate to their scalar models since their discrepancies are \(f^jP_{n-1-4j}(c)\). When a size-eight factor occurs, at most four further degrees remain. They are scalar, except for a possible order-five discrepancy proportional to \(f\); the already imposed ordinary and once-marked moments on the eight-profile cover both cases. In a larger branch \(A\boldsymbol\Phi_t\) at most three other degrees remain, scalar on every nonzero-weight stage. Equation (3) transfers multiplication by \((1-c)^j\) on the output to multiplication by \((1-c)^{j+1}/(j+1)\) on its input, exactly as scalar integration by parts. For \(j=3\) that input has size at most eight; for \(j=2\), at most nine. Induction on the branch size proves the original tree conditions, not merely that numerical residual intervals contain zero.

All 7,813 original elementary weights through order twelve are replayed; a specific size-thirteen tree has residual in \((2.5811,2.5813)10^{-6}\). Arithmetic throughout encloses the entire validated parameter box and old constants. The executable also checks lower triangularity, both complete adjoints, both new residual identities, equality of every prior through-eight profile, and \(d_2\) on all 486 originals through nine.

## What must change to get order thirteen

The same abscissae, weights and through-eight profiles already generate too much dimension by multiplication alone. Write \(U,V\) for the two nontrivial unary columns of the preceding rank-sixteen construction. Among valid profiles and their linear combinations through size \(n=9,10,11\) are
\[
 P_{n-1},\quad h,h^2,\quad fP_{n-5},\quad f^2P_{n-9},
          \quad U P_{n-8},\quad V P_{n-8}.
 \tag{4}
\]
The replay gives explicit nonzero first-coordinate minors of sizes 18, 19 and 20, respectively. In (4) at size ten, \(\ell\) annihilates *every* displayed column by the scalar and marked moments; consequently it spans the full annihilator of these nineteen independent directions. This is a claim about physical columns including all repeated or unweighted sites. At size eleven the span in (4) is the whole stage space.

Suppose an order-thirteen tableau kept these abscissae, weights and all true profiles through eight. The elementary weight equations imply \(d_k^\top|_{V_{13-k-1}}=0\) by integrating scalar powers against a rooted-tree profile. At size eleven, (4) forces both \(d_0\) and \(d_1\) to vanish globally. At size ten it forces \(d_2\) to be proportional to \(\ell\). Since \(\ell_{20}\ne0\) and \((d_2)_{20}=0\), this says \(d_2=0\). But its penultimate coefficient is \(b_{19}(1-c_{19})^3/6\ne0\), a contradiction. Thus an order-thirteen attempt on this geometry has to change some through-eight vector; in fact the following strengthening excludes any order-thirteen completion with these scalar data and the original first nine rows.

The order-thirteen obstruction already follows from **the scalar geometry \((\mathbf c,\mathbf b,\mathbf f)\) and the fixed first nine physical rows**. First the same ranks 19 and 20 have certified minors using only powers of \(c\), the two columns \(h,h^2\), and clock multiples of \(f,f^2\). At sizes ten and eleven these signed determinants are respectively in \((-8.300,-8.299)10^{-63}\) and \((1.486,1.487)10^{-59}\). They use no size-eight unary output. Thus it suffices to show that an order-thirteen method with the same \((\mathbf c,\mathbf b,\mathbf f)\) has no freedom in \(\mathbf h\) either.

The possible nonzero entries of \(b_i h_i\) are restricted to the eleven new stages, whose clocks are pairwise separated by more than .0629. This follows from the fixed first nine rows and \(b_2=b_4=0\). If this row were nonzero, its moments against \(1,c,\dots,c^9\) would vanish by order thirteen, so its eleven entries would be a nonzero multiple of \(1/N'(c_i)\) at the eleven roots of their monic hull \(N\). In particular all eleven entries would be nonzero. The size-eight product \(hf\) also has zero scalar model, giving \(\sum_{i=10}^{20} b_i h_i f_i c_i^j=0\) for \(j\le5\). On eleven distinct sites these six equations say exactly that \(f\) is the evaluation of a polynomial of degree at most four: evaluation of \(P_4\) has dimension five, is in this kernel by the barycentric identity, and the kernel has dimension five. But the determinant of the columns \(1,c,\dots,c^4,f\) at the first six of those stages lies in \((-4.825,-4.824)10^{-7}\). Thus \(b_i h_i=0\) throughout, and all eleven new weights are nonzero, forcing the new \(h_i\) to be zero as in the constructed tableau. This completes the stronger exclusion. It leaves changed scalar geometries, changed inlets, and the general twenty-stage order-fourteen question open.

Run the standalone replay with Python, python-flint and SymPy. It verifies the pinned source packet and exports the full tableau as A12 and w. No new Lean or general numeric bound is claimed.
