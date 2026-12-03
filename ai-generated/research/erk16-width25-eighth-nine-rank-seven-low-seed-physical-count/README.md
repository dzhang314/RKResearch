# In the matched low-label reverse chart there is at most one seed triple

Let \(K\) be a field with \(16!\ne0\), and an original strictly
explicit 25-stage Runge–Kutta tableau have ordinary rooted
order sixteen. Use rooted grades equal to size minus one.
Write \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), \(s=Nb-yb\),
\(d=2N(yb)-y^2b\), and use the actual pure/full spaces
\(F_j,E_j\) and original reverse monomial flags \(L_j\).
Assume \(f_8=9,\ s=0,\ \dim L_6=7\), and \(1\le n\le3\)
distinct numerical labels on the physical nonzero \(d\)-sites.

In the [low-label cyclic reduction](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md)
let \(U\) be the largest invariant row subspace of \(L_4\).
Assume its rank \(k\) equals \(n\) (automatic when \(n=3\)).
Then the number \(m\) of original nonzero \(d\)-sites is either
\(2n\) or \(2n+1\). In the first case each numerical seed fibre
is an actual pair. In the second exactly one has three physical
seed sites, the others are pairs, and the original terminal
output weight satisfies \(b_t=1/72\).
These conclusions exclude every other physical seed census in
this matched chart; they do not exclude the two survivors.

## 1. The terminal-unpaid pure direction limits the seed count

By the cyclic reduction \(U=D_n=dK[Y]_{\le n-1}(y)\),
and the actual pointwise products \(dF_5\) are in \(U\).
Thus every \(F_5\) column is uniform on each original
physical nonzero-\(d\) fibre. This is a stagewise identity
there, obtained by division by the actual \(d_i\ne0\).
The [paid forward Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
and the literal \(f_5,f_6,f_7=5,6,7\) ranks yield the
two true clock spans \(F_6=F_5+YF_5\), \(F_7=F_6+YF_6\).
Indeed stability of either earlier space charges at least
three pure ranks, beyond its single step. Thus
\[
                              W=F_7+YF_7\subseteq F_8
\]
is also seed-uniform. It has rank at least eight:
invariance of the rank-seven \(F_7\) would force at least
four new pure ranks in \(F_8\).

Let \(S=\{i:d_i\ne0\}\), with \(m=|S|\). The restriction
\(E_8|_S\) has rank \(m-n\): its annihilator on \(S\) is
exactly the set of original \(E_8^\perp\)-rows supported
in \(S\). In the cyclic description
\(E_8^\perp=U+hK[Y]_{\le6-n}(y)\), any such row must
belong to \(U\). Its possible \(h\)-polynomial would
otherwise have at least \(10-2n>6-n\) distinct actual
zeros at the \(h\)-clocks outside the numerical seed
labels. Conversely every member of \(U\) is
supported in \(S\).

The uniform seed trace of \(W\) and the ordinary
scalar models of degree at most eight together lie
in the rank-\(n\) uniform trace space. Since
\(E_8=F_8+K[X]_{\le8}(c)\) and the rank-nine \(F_8\)
has at most one additional direction beyond \(W\),
we obtain \(m-n\le n+1\). Every signed \(d\)-pool
is zero by interpolation on its at most three
numerical labels against \(d\in E_{13}^\perp\).
Thus each fibre needs at least two original \(d_i\ne0\)
sites, giving \(2n\le m\le2n+1\). In particular
at \(m=2n+1\), the space of seed-uniform vectors
in \(F_8\) is exactly \(W\) of rank eight: otherwise
all of \(E_8|_S\) would be uniform.

## 2. The actual terminal pure model fixes the triple mass

The literal physical \(e_t\in E_8\) and \(b_t\ne0,\ c_t=1\)
are earned by the backward census. By pure and scalar
separation write \(e_t=w_t+P(c)\) with \(w_t\in F_8\),
\(\deg P\le8\). At the original origin both \(e_t\)
and \(w_t\) vanish, so \(P(0)=0\). Here \(d_t=0\)
and the original \(e_t\) is supported outside \(S\),
so \(w_t|_S=-P(c)|_S\) is uniform. In the triple
case this puts \(w_t\in W\).

Every original \(w\in F_7\) satisfies \(w_t^{\rm coord}=0\)
at the physical terminal: \(bw\in E_8^\perp\)
by the genuine pure product payment \(7+8+1=16\),
and pairing against \(e_t\) gives \(b_t w_t^{\rm coord}=0\).
The actual clock mark preserves this zero, so \(W\)
vanishes there. For the distinguished pure vector
\(w_t=e_t-P(c)\) above this says \(P(1)=1\).

Finally the original order moments of \(e_t=w_t+P(c)\),
tested by \(1,c,\dots,c^7\), are
\[
                   \int_0^1 X^i P(X)\,dX=b_t,\qquad 0\le i\le7 .
\]
The integral here is the formal polynomial primitive.
The paid weight-\(X\) Cauchy system gives uniqueness
among polynomials of degree at most eight with
\(P(0)=0\). For an explicit solution let
\[
            L(X)=\frac{1}{8!}\frac{d^8}{dX^8}\bigl[X^8(X-1)^8\bigr].
\]
The polynomial \(L\) is orthogonal to \(1,\dots,X^7\)
by eight integrations by parts: the appropriate
boundary terms vanish at both endpoints and the
eighth derivative of \(X^i\) is zero. Also \(L(1)=1\);
the coefficient of \(X-1\) there is \(8\cdot9=72\).
Therefore \(b_t X L'(X)\) solves the displayed
Cauchy system, by one integration by parts, and is
\(P\). All primitive denominators are at most sixteen
and the factorial and 72 are units. Consequently
\(1=P(1)=72 b_t\), as claimed. This calculation
uses the true terminal marker and does not assign
the same mass to any other row or pool.
