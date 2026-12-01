# A different forward rank: exact real 20-stage order eleven with eight live scalar sites

Use the true dense-five **eight-row** forward head
from the [guarded family](../erk12-twenty-f8-dense-five-regular),
specialized at its parameter \(3\) and scaled to its
literal terminal \(I_1D_F\). This is not the rational
nine-row forward block of the earlier
[rank-loss control](../erk12-triple-shared-rough-average-rankdrop-eleven).
Three reverse old observations are signed pairs;
two paid rough scalar copies at \(p\) and one paid clean
scalar at \(r\) are the other three old observations.
With eleven raw scalar rows, both literal forward
endpoint folds, and three literal old fusions, the
physical count is \(8+6+11-2-3=20\). This is an actual
ordinary method of **exact order eleven**. It is not an
order-twelve upper or an unrestricted no-go.

## Changed actual forward and scalar ranks

The scaled forward clocks are
\(0,2/9,1/3,2/3,2/3,13/15,13/15,1\).
The original, pinned rational-function source gives the
whole primitive matrix and dense decoder at parameter
three. All its original pivot functions are nonzero at
this specialization. Both evaluators and the final
primitive are literally the displayed rows.
The program recomputes the actual forward rooted
derivatives through size ten. With
\(K=X(X-1)\) and \(P_j=\mathbb R[X]_{\le j}\),
all rooted sources through size five vanish.
The genuine sixth-order source space \(H\) has
rank three; the cumulative prime spans from sizes
seven, eight, nine and ten respectively have
ranks \(5,6,7,8\) and equal \(K P_4,K P_5,K P_6,K P_7\).
A prime source means an original root whose immediate
children all have size at most five. In particular the
new H is not the previous two-dimensional
\(X(X-1)(2X-1)\langle1,(2X-1)^2\rangle\).

Use the following ten distinct scalar labels in reverse
coordinates:
\[
 0,\quad 1/25,\quad 13/100,\quad p=13/50,\quad 29/50,
 \quad r=37/50,\quad 24/25,\quad g_0,\quad g_1,\quad 1,
\]
where \(g_0,g_1\) are the ascending roots of
\[
 1481673915373593590Y^2-1905589066271368390Y
                         +535375825423890243 .
\]
They are isolated in \((414/1000,415/1000)\) and
\((871/1000,872/1000)\), respectively, by exact signs
and degree. All scalar masses are positive by rational
outward interval evaluation of the cardinal integrals.
The exact real quadratic-field calculation verifies
all twelve scalar moments. The two actual copies at
\(p\) each have half its aggregate mass.

## Original rough shared observations and true rank loss

The real old labels are \(0,1/25,13/100,p,p,r\).
Take the normalized tap \(b\gets a\) to be
\(9049/16336\) in old-horizon units \(p=1\).
As in the previous rough-average construction,
solve the strictly causal real cubic equations on
the two successive physical \(p\) rows with opposite
nonzero \(d=Lc-c^2/2\). Their weighted evaluator
\(\ell_p\) reads the true cubic but its weighted
primitive is not truthful on all actual cubic inputs.
The clean shared \(r\) row pays the actual lower reads.
Its remaining tap makes the two old deficits
\[
 M_p=\ell_p L-I_pD_R,\qquad M_r=L_B-I_rD_R
       =\nu M_p,\qquad \nu=-47915/1859 .
\]
The actual \(M_p(Cd)\ne0\).
The exact solver checks the full original
\(1,c,c^2,c^3,d,Cd\) frame and every true word through
length three. The full actual fourth-excess space \(V\)
has rank three; every actual excess satisfies
\(\sigma(r)=\nu\sigma(p)\). On this actual space
\(I_p,I_r,I_t\) have rank **exactly two** at
\(t=1/25\) in physical units, with \(I_p,I_r\)
independent. The weighted \(p\) copies are not
replaced by a new physical row.

## Actual 20-row build and all-tree proof

Keep the two \(p\) copies first, followed by \(r\),
then \(1/25,13/100,g_0,29/50,g_1,24/25,1,0\)
in reverse scalar chronology. On the eight effective
nonendpoint labels, use the actual direct action
\(z_i M_p\), where \(z\) is the unique profile
orthogonal to \(\lambda K P_5\) with \(z(p)=1,z(r)=\nu\).
Its actual anchored read is rank one. An arbitrary
original fourth word \(W\) differs by \(z m(W)\) on
the scalar labels (averaged only at the repeated
site), with \(m(W)=-\sigma(p)\). After these choices
solve the genuine \(H\)-weighted length-four primitive
equations for the strict scalar taps on the six other
nonendpoint observations. The affine rank is **nine**
on the fifteen taps; all original 16 length-four
words and all three H rows are tested again on the
resulting entire reverse matrix.

The signed reverse transpose verifies each original
normalized negative-old column against its actual
matched scalar. Both endpoint columns have zero
outgoing entries and the existing forward attachment
row, rather than just equal abscissae. Adding rows'
outgoing columns and weights across those five true
fusions gives \(\mathbf{25\to20}\) strict physical
rows, pairwise distinct. The rough \(p\) copies
transmit and remain distinct.

The independent literal leaf-graft recursion checks
all **3,047** original rooted equalities through size
eleven. The first failed size-twelve tree is
~~~text
[[][][][][][[][][][][]]]
~~~
Its normalized defect is exactly nonzero in the
quadratic field (approximately \(0.0001718039666443\)).
The literal recursion does not use reduced equations
as substitute order checks. A separate
[high rank-one veto](../erk12-f8-triple-shared-rank-one-veto)
and [signed rank-two veto](../erk12-f8-triple-shared-rank-two-veto)
concern this prescribed architecture, not arbitrary
real width-20 tableaux.

## Replay

Python 3 and SymPy. Set RK_RESEARCH_DIR if read
from a scratch location; the original forward
opening and rooted utilities are pinned by checksums.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B old.py | cmp - old.log
SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
