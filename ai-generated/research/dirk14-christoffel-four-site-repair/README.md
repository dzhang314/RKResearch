# Exact four-site local nonlinear repair

This is a physical two-row extension of the
[ten-old Christoffel bank](../dirk14-christoffel-virtual-old-audit/README.md),
not an order-fourteen tableau. The two new forward rows come first
in the new bank and have clock \(s=-46/63\), the two old pilot
rows' common numerical clock. These four rows can repair the
actual size-nine variance in their own signed weighted sum.
The other eight new rows have not been supplied.

## Actual raw linear laws

Let \(a,b\) be the two actual old errors on the primitive of the
size-four bush with stage vector \(c^3\). They are distinct and
nonzero. Write \(\lambda a+(1-\lambda)b=0\) for the original
virtual-copy weights. As functionals on all ten old coordinates,
put
\[
 F=\lambda A_9+(1-\lambda)A_{10},\qquad
 H=(A_9-A_{10})/(a-b).
\]
The exact old packet gives \(F(v)=J D(v)(s)\) on all raw inputs
(\(J=\int_0^c\), \(D\) is the actual degree-five decoder).
The following identities are therefore identities of literal rows:
\[
 A_9=F+aH,\quad A_{10}=F+bH,\quad H(c^3)=1 .
\]
The exact all-tree test through child size three gives \(H(v)=0\)
there. In particular the common row sum is exactly \(s\).

Append two genuine lower triangular rows with zero new-column
entries: \(F+xH,F+yH\) where \(x=2a-b,\ y=2b-a\).
Thus \(x+y=a+b\), \(x-y=3(a-b)\), and
\(xy-ab=-2(a-b)^2\). On the exact real fixture \(x,y\) are
nonzero. These formulas apply to every old projection of an input
tree, irrespective of the remaining eight stage rows.

For a desired nonzero aggregate mass \(B_s\) at this group,
use \(B_o=B_s/(1-ab/(xy))\) and \(B_\ell=-B_oab/(xy)\).
The old weights are \(B_o\lambda,B_o(1-\lambda)\);
the new weights are \(B_\ell y/(y-x),-B_\ell x/(y-x)\).
All are nonzero. The old normalized second and third error
moments are \(v_2=-ab\) and \(v_3=(a+b)v_2\).
The signed four-site error moments of powers one, two and
three are zero, respectively, since the new normalized
moments are \(0,-xy,-(x+y)xy\).

For an actual rooted tree \(\tau=[\tau_1,\ldots,\tau_j]\),
the four co-site contributions are values of
\[
          \prod_i(F(v_{\tau_i,O})+e H(v_{\tau_i,O}))
\]
at \(e=a,b,x,y\), with the actual physical old inputs
\(v_{\tau_i,O}\). Through root size fourteen, at most three
factors have nonzero \(H\): each such child has size at
least four. The whole grouped contribution is consequently
exactly \(B_s\prod_iF(v_{\tau_i,O})\) through fourteen,
including the actual double size-four bush (size nine)
and the triple (size thirteen). **This is a grouped identity,
not total RK order or a claim that the virtual primitives
are individually exact at high grades.** The replay uses
\(B_s=1\); the identity holds for all other nonzero \(B_s\)
by a common weight rescaling.

## True rooted residual budget

For later completion of this particular fold, let \(E\) sample
late clocks, \(v_O,v_L\) be the old and new restrictions, and
\(Z(v)=v_L-E D(v_O)\). Let \(Z_m\) be the span of the actual
rooted residuals through size \(m\), \(W_m=Z_m^\perp\).
The late primitive has the form
\[
       (Av)_L=E J D(v_O)+N Z(v)+k H(v_O),
\]
where \(k\) is \(x,y\) on the two new co-site rows and zero
elsewhere, and the first two forward rows of \(N\) are zero.

The ordinary low decoder is exact through child size six.
Hence \(Z_4=0,\ Z_5=\langle k\rangle\) (the unary on the
size-four bush actually gives \(k\)). If an order-fourteen
completion exists, testing the next unary with clock pads
shows
\[
                b_L^\top c^j Nk=0\qquad(0\le j\le8).
\]
Indeed \(Z(Av)=Nk+kH(v_O)\) on this size-five input, and
the last summand has zero signed weight at its own clock.
On any eight remaining distinct and live numerical clocks
different from \(s\) these moments force \(Nk=0\) (the two
co-site outputs of \(Nk\) are already zero by construction).

The grade-seven scalar polynomial band is already obtained
using children of sizes at most three. The grade-eight
band \(B_3P_4\), with \(B_3=c(c-1)(c-s)\), is already
obtained using children of sizes at most four, as checked
by the exact bank replay under the child-cutoff extension
below. At most one factor then reads a nonzero \(H\).
For those size-eight or smaller trees the new raw residual
is the sampled polynomial plus a multiple of \(k\);
that multiple can be subtracted inside \(Z_8\).
Thus \(E B_3P_4\subset Z_8\) is a true band, not a
shallow replacement for \(Z_8\).
Multiplication by \(c\) on stage profiles is another
leaf at the root. The difference
\(Z(cv)-c Z(v)=E(cD(v_O)-D(c_Ov_O))\) lies in \(E B_3P_3\)
by the three old evaluation identities. This gives
\(E B_3P_{m-4}\subset Z_m\) for all \(m\ge8\).

At each size-at-most-eight input the two new co-site
stage deviations from \(D(v_O)(s)\) are in the line
\(\langle(x,y)\rangle\): no rooted product can involve
two unequal factors at these sizes. The individual
size-nine square has late residual
\(E q_9+2(s^4/4)k+k^2\), where \(q_9(c)=c^8/16-D(v_O)(c)\)
vanishes at \(0,1\) and \(q_9(s)=-v_2\).
For the endpoints this is the genuine old primitive
of the size-four bush; for \(s\) it is the actual
variance. Let \(\psi\) be the degree-eight polynomial
obtained from \(c(1-c)\) times the monic degree-six
polynomial orthogonal for weight \(c(1-c)\), scaled so
\(\psi(s)=1\). Its normalization and six integrals
\(\int_0^1 c^j\psi=0\), \(0\le j\le5\), are replayed.
Subtracting \(E(q_9+v_2\psi)\in E B_3P_5\) and a multiple
of \(k\) shows
\[
               \zeta=k^2-v_2 E\psi\in Z_9.
\]
The pair restrictions of \(k,\zeta\) are independent:
their determinant is \((y-x)(xy-ab)\). Thus one local
pair-supported covector is available in \(W_8\), and none
remains in \(W_9\). The local centered cubic is
\((x+y)\zeta-xyk\) on the pair; it contributes no third
pair-supported direction. Under scalar quadrature \(P_{13}\)
with the stated old weight split, \(b_L^\top c^j\zeta=0\)
for \(0\le j\le5\): the old mass \(B_o\) at \(s\)
is subtracted from the zero Jacobi integral and the two
new weights contribute \(-B_o v_2\) at \(s\).

Finally, **if the eight other late labels are distinct,
live and disjoint from the three roots of \(B_3\)**,
the first eight reverse components of the true \(W_8\)
have dimension at most three. The band \(E B_3P_4\) is
zero on the omitted pair at \(s\) and has five independent
restrictions to the other eight labels (Vandermonde);
hence its annihilator there has dimension three.
The local line is therefore not a fourth independent
direction on the earlier eight reverse slots. No generic
distinct completion or stage bound follows from the fixture.

## Replay

Requires the frozen sibling bank replay. No third-party module.

~~~sh
node replay.js | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
