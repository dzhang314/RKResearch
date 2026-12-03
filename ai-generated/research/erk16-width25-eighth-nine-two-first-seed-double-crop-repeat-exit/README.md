# The flat simultaneous-crop chart cannot have extensive repeats of the cyclic row

Assume the original width-25, ordinary order-sixteen,
paid-field four-first-seed-site hypotheses of the
[simultaneous crop](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md).
In addition assume the genuine pure ranks are
\((f_5,f_6,f_7)=(5,6,7)\); \(f_8=9\) remains in force.
Use the crop notation \(B,\beta,h\) and
[the exact low fits](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md).
Write \(I=\{i:h_i\ne0\}\), \(m=|I|\), and let \(n\)
count its distinct numerical reflected labels. Then:

* \(F_4\) has a nonzero fourth fit, \(f_4=4\), and
  its genuine one-dimensional fit has a kernel of codimension
  one in \(F_4\), hence dimension three.
* \(m-n\le6\), in particular no case with \(m-n\ge8\)
  survives. These are counts of actual retained \(h\)-sites.

For the original literal-terminal chart the flat ranks
and \(n\ge8\) follow from the
[terminal-debited support count](../erk16-width25-eighth-nine-two-first-seed-pairs-late-suffix/README.md).
If every signed numerical \(h\)-pool is zero, then
\(m\ge2n\), so this original literal zero-pool case is
excluded in every paid field. This corollary does **not**
exclude a literal chart with any nonzero signed \(h\)-pool.

## 1. The flat rank steps and the common blind projection

Throughout \(H\) is the literal space of off-origin axes
with \(h_i=\beta_i=0\), \(H\subset F_8\),
and \(\pi\) is restriction off those actual axes.
It is invariant under the clock. The true pure flag on the
crop inherits the separated spaces and original unary and
clock operations at all of these grades. The
[paid Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
are applied to those spaces, with no full ordinary
order-sixteen assertion for the crop.

The single steps yield
\(F_6=F_5+YF_5,\ F_7=F_6+YF_6\):
invariance of either earlier space would cost a gain of
three, not one. Also \(F_7\) is noninvariant, since its
outgoing gain if invariant is four, exceeding the actual
increase of two into \(F_8\). Thus at most one direction
of \(F_8\) is outside \(F_7+YF_7\).

If \(\dim(F_7\cap H)\ge6\), there is an immediate contradiction.
Indeed \(B(F_7\cap H)\subset F_8\), and \(H\subset F_8\)
gives
\[
                   \dim\pi(F_8+BH)\le f_8-\dim(F_7\cap H)\le3 .
\]
There are at least six numerical labels on \(I\), and
none of its sites is removed by \(\pi\). Choose the first
four different nonorigin labels in the strict physical
order of the nonblind sites, omitting the value \(1\)
of the origin and any earlier numerical repeats.
Write them \(a_1,a_2,a_3,a_4\), and put
\(W=(Y-1)(Y-a_1)(Y-a_2)(Y-a_3)\). For each
polynomial \(p\) of degree at most three, \(Wp\) is
zero at every earlier nonblind donor of each chosen
receiver. Thus the four \(B(Wp)(y)\)-reads come from
the **same** \(H\)-supported restriction of \(Wp(y)\).
Their primitive column with entries
\(\int_{a_j}^1 W(Y)p(Y)\,dY\) consequently lies in the
same image of \(\pi(F_8+BH)\), by the true grade-eight
primitive law. But the four primitive reads are
independent: a primitive of degree at most eight in
their kernel has four double roots \(1,a_1,a_2,a_3\)
and one further root \(a_4\). Its derivative must
then vanish, hence \(Wp=0\). This is the
[four-receiver argument](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
on the actual crop data, not a theorem transferred
by assuming the crop has its missing order.

## 2. The fourth fit cannot vanish

Suppose the fourth fit is zero, so \(F_4\subset H\).
Paid strict growth gives \(3\le f_4\le4\).
If \(f_4=4\), the single step into \(F_5\) and
the paid outgoing gain of at least two in the
invariant case force \(F_5=F_4+YF_4\subset H\).
The next two marks also lie in \(H\), contradicting
the common projection bound in Section 1.
If \(f_4=3\), the paid incoming gain for an invariant
\(F_4\) would give \(f_4\ge f_3+2\ge4\).
Thus \(\dim(F_4+YF_4)\ge4\), all in \(F_5\cap H\).
The rank of \(\pi F_5\) is at most one. Zero rank
again makes \(F_7\subset H\), impossible.

In rank one, if the projected clock mark increased
the rank to two in \(F_6\), the pure ranks \(5,6\)
would force both \(F_5\cap H\) and \(F_6\cap H\)
to be the very same rank-four space. Marking the
first stays in the second, so this rank-four core
would be \(Y\)-invariant. Its outgoing rent at
grade five would force \(f_6\ge4+3=7\),
contradicting six. Hence the off-\(H\) line is
itself invariant, remains the full projection
through \(F_7\), and \(\dim(F_7\cap H)=6\).
Section 1 again contradicts it.

Therefore the fourth fit is positive, so has rank one.
If \(f_4=3\) then \(f_3=2\); \(F_3\) cannot be invariant
by the outgoing gain of two into \(F_4\). Consequently
\(F_4=F_3+YF_3\subset H\) because \(F_3\subset H\).
This is impossible, so \(f_4=4\) and the fit kernel
has the asserted dimension. Also \(F_5=F_4+YF_4\)
by the single step and the outgoing gain of two if
\(F_4\) were invariant.

## 3. Physical nonuniform restriction rank

Every \(F_4\) column is uniform on each numerical fibre
of \(I\) by its true pointwise \(h\)-fit, dividing only
at individual \(h_i\ne0\). All subsequent pure columns
through \(F_7\) remain uniform there, by the three mark
identities just proved. The \(Y\)-mark span of \(F_7\)
remains uniform, and at most one direction beyond
it occurs in \(F_8\). Thus \(F_8|_I\) has at most one
dimension modulo the space of all fibre-uniform columns.

On the other hand the **full** crop annihilator
\(E_8^\perp=hK[Y]_{\le4}(y)\) is supported on \(I\)
and has rank five. Any annihilator of \(E_8|_I\)
can be extended by zero to an annihilator of \(E_8\);
conversely every displayed row restricts there
without loss. It follows that
\(\dim(E_8|_I)=m-5\).
The ambient fibre-uniform space on these \(m\) actual
coordinates has dimension \(n\). The actual scalar
part of \(E_8\) also projects to zero modulo that space,
so the nonuniform quotient of \(F_8|_I\) has rank at
least \(m-5-n\). In particular for \(m-n\ge8\) this
lower bound is at least three. Comparing with even
the rank-one upper bound gives \(m-n\le6\).

Only the final zero-pool corollary uses the fact that
opposite nonzero signed entries must share a numerical
label. The restriction count, and \(m-n\le6\), do not
assume that arbitrary signed pools vanish.
