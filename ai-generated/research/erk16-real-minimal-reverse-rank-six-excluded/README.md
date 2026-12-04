# A minimal six-dimensional quadratic reverse flag is impossible over the reals

Consider a real strictly explicit tableau with the actual reflected coordinates \(\mathbf y=\mathbf1-A\mathbf1\), \(Y=\operatorname{diag}(\mathbf y)\), \(N=A^{\mathsf T}\), and quadratic seed
\[
                  \mathbf d=2N(Y\mathbf b)-Y^2\mathbf b .
\]
Put \(D_j=\{\mathbf d\odot Q(\mathbf y):\deg Q\le j-1\}\). Suppose the ordinary reflected moments hold through degree seven, \(\mathbf d^{\mathsf T}\mathbf y=0\), and the actual flag pays
\[
 ND_j\subset D_{j+1}\ (1\le j\le3),\qquad
 N(Y^{m+1}\mathbf b)-Y^{m+2}\mathbf b/(m+2)\in D_{m+1}\ (0\le m\le5).
\tag{1}
\]
Then no such tableau exists. This is a reverse-only result. In particular it does not assume that \(Y\mathbf b\) is seed-supported, that the ordinary weights are positive, or that any chosen numerical clock has a single physical representative.

## 1. Work to the first genuinely weighted offseed coordinate

Under these same hypotheses the [signed reverse support obstruction](../erk16-real-minimal-reverse-flag-nonunit-offseed/README.md#1-the-general-signed-reverse-obstruction) proves that \(Y\mathbf b\) cannot be supported on \(\mathbf d\). Choose the **latest original physical** \(j\) with \(d_j=0,\ y_jb_j\ne0\). All later offseed coordinates have \(Y\mathbf b=0\), hence their contributions to \(Y^{m+1}\mathbf b\) vanish. Strictness means the normalized reverse equations of that proof apply exactly on the actual seed suffix \(S_j=\{i>j:d_i\ne0\}\): no other location can supply input to those rows. On that suffix use \(w_i=y_i b_i/d_i\) and \(Tf=N(\mathbf d\odot\mathbf f)/\mathbf d\) on seed; the actual polynomial partners \(R_m\) in (3) of the cited proof are supplied by (1). They need not satisfy the normalized equality on other seed rows for this argument.

The first reverse seed in this suffix exists and has a proper reflected clock \(a\ne0\) and \(w=-1/a\). Indeed the last original nonzero \(Y\mathbf b\) must occur on seed because at that last stage \(r\), strictness gives \(d_r=-y_r^2 b_r\ne0\). Since \(j\) is offseed, \(r>j\). No seed can occur after \(r\).

If \(S_j\) has at most three distinct clocks, the repeated-clock comparison (4) from the cited proof applies to every pair of equal-clock entries in \(S_j\). Its polynomial \((X-x)\prod_{\xi\ne x}(X-\xi)^2\) uses the at most three distinct possible predecessor clocks in \(S_j\), and all outside weighted inputs after \(j\) are zero. Thus \(w\) is constant on every numerical fibre in \(S_j\), even if that fibre has more than two physical copies. It is therefore the evaluation of a polynomial \(Q\) of degree at most two there. The two actual inputs \(Y\mathbf b\) and \(\mathbf d\odot Q(\mathbf y)\) agree at every \(i>j\), including offseed sites. Hence
\[
   (N(Y\mathbf b))_j
       =\bigl(N(\mathbf d\odot Q(\mathbf y))\bigr)_j=0
\]
by \(ND_3\subset D_4\) and \(d_j=0\). But \(d_j=0\) also implies
\((N(Y\mathbf b))_j=y_j^2b_j/2\ne0\), a contradiction.

If \(S_j\) has at least four distinct clocks, use its first four distinct clocks in reverse physical order. The duplicate comparison, Newton identities (5)–(6), and the \(R_1\) or \(R_2\) polynomial identity in the cited proof apply unchanged. In detail, each of those steps only uses physical input rows later than the row being tested; every such row is later than \(j\). The interpolation of \(TX\) is still a single true polynomial globally by \(ND_2\subset D_3\). Continue the same strict induction only until reaching \(j\), so there is still no extra offseed input. In the constant mode this gives \(Y^2\mathbf b=-Y\mathbf d/a\) at every physical \(i>j\). In the reciprocal mode it gives \(Y^3\mathbf b=-Y\mathbf d\) there. These equalities include offseed and unit sites since their corresponding inputs are zero. Applying \(N\) at \(j\) yields zero in either mode, again by \(ND_2\subset D_3\). On this offseed row the paid primitive of the respective input says instead that it equals \(y_j^3b_j/3\) or \(y_j^4b_j/4\), nonzero in either case. This is the other contradiction.

Both original possibilities for \(S_j\) are impossible. Combined with the supported-input case, this proves the claim.

## 2. Entire original real width-26 rank-six branch

In the real strictly explicit order-16, width-26, \(f_8=10\) chart, suppose the actual first reverse seed \(N\mathbf b-Y\mathbf b\) is zero and the actual monomial reverse flag has \(\dim L_6=6\). The [original minimal flags and seed label count](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#1-exact-minimal-reverse-flags-and-the-original-terminal) give \(L_j=D_j\), \(\dim L_j=j\) through six. The original [degree and causal payments](../erk16-paid-physical-weak-ingress/README.md#1-what-transfers-without-a-numerical-exceptional-prime) give exactly (1). The signed first moment is the direct order-four identity from the preceding packet. Thus **the entire stated rank-six branch is excluded**: all original seed multiplicities, both midpoint support types, all \(F_5\) traces, and all later pure ranks.

Consequently if the first reverse seed is zero at this midpoint, \(\dim L_6=7\) and \(L_6=E_8^\perp\), since the paid strict lower bound is six and the midpoint annihilator has rank seven. In this case the literal terminal axis belongs to \(E_8\): its original \(b_t\ne0\) by the width-25 floor, and \(\mathbf s=0\) gives \(y_t=0\); every actual generating residual, \(Y\)-mark, and \(N\)-advance of \(L_6\) is zero there. This is a necessary consequence for the remaining rank-seven chart, not its exclusion.

The nonzero first-seed charts, actual rank seven, and other eighth pure ranks are not closed here. No unconditional width-26 impossibility, changed stage floor, or Lean-native certification is asserted.
