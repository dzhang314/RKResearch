# A four-by-three causal obstruction to order twelve with localized D1

This excludes order twelve **only** for the fixed proper scalar
sites and their chronology of the
[balanced late-origin 7+13 chart](../dirk14-seven-old-late-origin-order-eleven/README.md),
with the same old decoder, the two first-forward raw helper rows
zero, all three size-six restores, raw \(D_0=0\), and actual first
adjoint \(D_1=d=(w_*/2)e_*\) at the last live origin. Retain the
order-fourteen family whose root children have size at most seven,
so every \(D_j\), \(0\le j\le6\), annihilates the actual size-seven
residual space. Any live split of the pooled origin mass is
allowed. Neither the formula tying \(D_2\) in the example nor any
higher adjoint shape is imposed. Different scalar sites or
chronologies, a nonlocal \(D_1\), and other folds are not excluded.

## Necessary conditions on the literal next adjoint

Use \(Z_s\) for the span of actual late residuals through size \(s\)
and \(Z_s^{\rm sh}\) for those whose root children have size at most
six. For \(7\le s\le9\) the latter spaces are
\(B_2P_{s-3}+\langle e_{\rm helper,1},e_{\rm helper,2}\rangle\).
These shallow residuals are fixed as the higher causal taps vary:
the old and raw helper rows are fixed, and all live stages use
the same pure primitives for children of size at most six by the
three restores. The finite rank check in the order-eleven
example therefore gives the same entire shallow spans here.
In particular \(Z_7=Z_7^{\rm sh}\).

Ordinary order twelve would imply \(D_1\perp Z_{10}\). For each
literal child profile up to size ten, expand the full adjoint
test \(b^\top X A v-b^\top X^2 v/2\) into clock-padded tree reads,
where \(X=1-c\); their total orders are at most twelve and their
ideal part cancels by integration by parts. With \(h=N^\top d\),
the residual at the last \(c=0\) row for a unary tree with child
residual \(z\) is \((Nz)_*\): the decoder primitive and the old
origin's nontrivial profile are both zero there. Hence
\(h\perp Z_9\). By unary and one-leaf padding of a size-seven
child, subtracting the polynomial remainder and helper
coordinates gives
\[
      h^\top Nz = (Xh)^\top Nz = 0 \qquad(z\in Z_7).
\]
Indeed the two residuals equal \(Nz\) and \((1-X)Nz\) modulo
\(B_2P_4\) and the helper units, which \(h\) kills.

The proper part of \(h\) is a cardinal density of degree at most
two. Its helper entries are zero. For the ten distinct proper
reverse clocks \(x_i\), put
\[
 \mu_i=\frac{1}{B_2(x_i)\prod_{j\ne i}(x_i-x_j)}.
\]
Then \(h_i=\mu_i R(x_i)\) for some \(R\in P_2\).
To see this, the cardinal leading-coefficient identity
annihilates all powers of degree up to eight on ten nodes.
The displayed vectors therefore annihilate \(B_2 P_6\), and
have the full three-dimensional kernel by Vandermonde.
There is no constraint from \(B_2P_6\) at the repeated origin.
At the first reverse proper clock \(y\), the two chronological
equations \(D_0=0,D_1|_y=0\) force
\(h_y=-w_y y^2/[4(1-y)]\ne0\). This is independent of the
split of the pooled origin mass.

## Two supported test inputs leave a three-column exact matrix

Let \(Q_3\) be the hull in \(X\) of the first three proper forward
sites. For \(j=0,1\) take \(z_j=B_2Q_3 X^j\) with zero entries on
the helpers. Both are actual \(Z_7\) inputs. By triangularity,
\(Nz_j\) is zero up to and including those first three proper
rows. It is also zero at the last origin since \(h^\top z_j=0\).
Thus it is supported on the seven available later proper
positions, with no liveness assumption on individual output
coordinates. For the degree-six cardinal polynomial \(L_i\)
at such a position, the seven earlier adjoint identities force
\[
             (Nz_j)_i=\frac{1}{w_i}
                     \int_0^1 (J_XL_i)(X)z_j(X)\,dX .
\]
Both integrands have degree at most thirteen. This uses genuine
signed scalar exactness; all weighted copies contribute zero on
the right through \(B_2\). The replay also checks all seven
actual moment equalities for each of these two supported
vectors.

The four equations \(h^\top Nz_j=(Xh)^\top Nz_j=0\) now give a
four-by-three matrix on the coefficients of \(R\). All four
three-row submatrices have exact rank three in the fixed real
field. Thus \(h\) vanishes at every proper site despite the
live first proper contact. No pivot in an unknown tableau,
no prospective high coefficient, and no placement of \(D_2\)
or \(D_3\) enters this contradiction.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
