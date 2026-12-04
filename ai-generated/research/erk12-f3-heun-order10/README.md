# A 19-stage order-ten method with a three-row Heun derivative head

This is an exact real algebraic construction for a \(3+16\) physical allocation. It is strictly order ten, with all 1,205 original rooted-tree weights checked directly. It gives a new shorter-head scaffold, not an improved stage bound for order eleven or twelve.

## Three physical old rows and the first two actual inputs

The old head is the two-stage Heun order-two tableau followed by its literal output evaluation. Its quadratic derivative decoder in forward coordinate \(X\) is
\[
              D(X)=(1-X,\ 3X(1-X),\ 3X^2-2X).
\]
It is exact on normalized original profiles through size two, selects the old first and third stages at \(0,1\), and its integral equals the third physical row. Write \(T=1-X\), \(K(T)=T(T-1)\), \(Jg(T)=\int_T^1g\).

For the size-three bush and chain, the compensated sources are \(K\) and \(-2K\). The stipulated honest primitive is \(BEK=EJK-JK(a)e_r\). Also integrate \(E(KT)\) honestly. The literal first honest contact can pay both with a single rough tap if \(a=J(KT)(b)/JK(b)\), which here is \(a=19/35\) at \(b=1/5\). The fixed denominators are nonzero. The thirteen honest labels are \(1/5,1/14,\ldots,12/14\) in physical order, followed by a same-clock signed mirror of the early rough row and the retained reflected-zero endpoint. This gives sixteen raw stages in addition to the three old ones.

The actual fourth-grade source space is a graph:
\[
        S_4=\{\,E h+6JK(a)h(0)e_r:\ h\in(1-T)\mathbb R[T]_{\le2}\,\}.
\]
The normalized old endpoint values of the two size-four unary roots above the size-three bush and chain are \(3/2\) and \(0\). Their literal rough deviations equal \(6JK(a)\) times the compensated boundary values \(-1/2\) and \(1\), and all other size-four roots have both deviations zero. Thus \(S_4\) has rank three and **does not contain a pure rough coordinate**. A useful basis is \(EK,E(KT),X_K\), where \(X_K=EJK-JK(a)e_r\). Integrating its first two directions honestly leaves one actual size-four primitive error on the honest and retained stages,
\[
                         U\coloneqq BX_K-EJ^2K .
\]

## Use one available score direction before freezing the primitive trace

There are fifteen distinct scalar labels, including the endpoints. Add twice the normalized constant barycentric direction to the cardinal-integration scores on those labels. Its entry at \(T_i\) is a fixed nonzero scale times \(1/P'_{15}(T_i)\). This preserves scalar quadrature through degree eleven, which is enough for every scalar calculation here. The outer rough and mirror scores are \(1,-1\) at the same clock; only the old scalar origin is scored in the head.

The actual late columns give an affine multiplier \(N/\nu\) for \(N=\nu B\) and a genuinely quadratic one for \(D_3/\nu\), with all displayed physical pivot equations verified. The lower linear core with these cofactor shapes has 110 equations in 105 potential entries and uses 80 pivots. As a direct check, with no Gram repair it passes all 200 roots through eight and all 276 size-nine roots other than \(4+4\) mixed roots. The remaining ten are precisely multiples of the signed square of \(U\).

Before searching for two marked Gram zeros, impose the two new **linear** trace requirements
\[
              \lambda T^5 U=0,\qquad \nu T^3 U=0.
\]
The first is the actual new \(D_5S_4\) mark. For the second, use \(D_3\) on the genuine size-six profile with a size-four child and one leaf. The genuine quadratic \(D_3/\nu\) and the previous marks leave exactly the cubic \(\nu\) pairing. The two conditions have rank two on the four independent affine directions of \(U\). At the unshifted cardinal scores their exact constrained square maximum is negative, which is why those scores cannot produce this continuation.

At the shifted scores the exact constrained stationary maximum is positive. On the resulting two-dimensional trace plane simultaneously require \(\sum\lambda_i U_i^2=\sum\lambda_i T_iU_i^2=0\). The two conics have a degree-four elimination polynomial and two guarded real roots. Their linear subresultant is invertible at each root. The replay selects the first real root, whose isolating interval is \((-7656/15391,-4361/8767)\), and reconstructs the trace in its exact quartic field.

## Freezing the trace makes the remaining equations linear

Fix this entire \(U\) vector. All literal rooted stage profiles through size five are then fixed: every primitive of a child of size at most four follows from the two honest integrations, this one \(U\) direction, and the fixed rough correction. The original size-six profiles now depend affinely on \(B\), since a variable child can only be the single size-five child. The potentially quadratic unary size-seven profile is paired with \(\nu\), which turns its extension into the fixed \(N\) pairing on its affine size-six child. Thus the \(S_7,S_6,S_5,S_4\) conditions on \(\nu,D_3,D_4,D_5\) respectively are affine. The \(4+5\) mixed primitive equations are also affine, since \(U\) is fixed and the true size-five input profiles are fixed. Lower mixed terms containing a size-three primitive cancel on the signed rough pair, and the two \(4+4\) Gram marks have already been paid.

The exact continuation solves all 90 selected actual affine readings on the 21 genuine homogeneous directions preserving \(U\). It uses a verified 12-pivot system and checks all 90 equalities. No existence measure based on normalized residual tolerances is used.

## Independent original-tree output

Run `python3 erk12-f3-heun-order10-20261204.py` with SymPy. The replay computes the physical tableau directly, then checks the original rooted recursion over its real quartic field, independently of the compensated derivation. It scales the field generator to a monic integral relation and computes each profile as four integer coefficients with an exact stage denominator power. The optional system GMP acceleration changes arithmetic speed only; set `HEUN_PURE_INT=1` for the portable integer path.

Every one of the 1,205 original rooted weights through ten is exact. The ordered original-weight stream has SHA256 `0ab014be4718707b23215d2211a171081ddd334669c1e7a31587a396974f1146`. The first strict failure at size eleven is the root with six leaf children and the size-four unary-over-size-three-bush as its other child. Thus this is a strictly order-ten, not order-eleven, construction. The separate strict order-nine example for the same head is superseded and is not a dependency.
