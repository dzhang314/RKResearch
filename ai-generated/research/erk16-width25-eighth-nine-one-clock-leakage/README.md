# In eighth-rank-nine terminal slack, seventh-grade leakage has one clock

Consider an original strictly explicit 25-stage tableau of ordinary
rooted order sixteen over a field with \(16!\ne0\).
Use original pure and full spaces \(F_j,E_j\) in rooted grade
\(j\) (size minus one). Let \(t\) be the physical last stage,
\(c=A\mathbf1,\ y=1-c,\ C=\operatorname{diag}(c)\),
\(Y=\operatorname{diag}(y)\), \(N=A^{\mathsf T}\),
\(s=Nb-yb\), and \(d=2N(yb)-y^2b\).
Assume
\[
           f_8=9,\qquad s=0,\qquad\dim L_6=6,\qquad e_t\notin E_8 .
\]
On the actual nonunit live zero-seed set
\[
                         J=\{i:d_i=0,\ y_i b_i\ne0\},
\]
all \(F_6\) columns vanish. The \(F_7\) read is zero or a single
line supported on **one numerical clock**; if \(f_7=f_6+1\) it
is zero. A compensated polynomial mask can then kill an
individual read at any singleton clock in its actual support.
This is a physical rank lemma, not a positive-fit exclusion.

## 1. The actual compensated coordinate produces the right rank-one read

By the [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md),
\(b_t\ne0,\ y_t=d_t=0\) and
\((E_8^\perp)_{t=0}=dK[Y]_{\le5}(y)\).
Choose an actual annihilator row \(\ell\in E_8^\perp\)
with \(\ell_t=1\), which exists because \(e_t\notin E_8\).
For \(d_i=0\), the column \(e_i-\ell_i e_t\) belongs to \(E_8\):
the displayed terminal-zero band kills it, and so does
\(\ell\); these rows span the full annihilator.
The paid product at size \(7+8+1=16\) now gives
\[
               b_i w_i=b_t\ell_i w_t\qquad(w\in F_7,\ d_i=0).
                                                               \tag{1}
\]
This does not require an individual \(e_i\) or the terminal
axis to be in \(E_8\).

Apply (1) to \(Yv\in F_7\) with \(v\in F_6\).
Since its terminal read is zero, \(y_i b_i v_i=0\);
hence \(v_i=0\) on \(J\). For every \(w\in F_7\), equation (1)
shows that the image under restriction \(\Pi_J\) is contained
in one line, with no assumption about the clocks of \(\ell\).

## 2. If it hit two clocks, a rank-seven kernel would be invariant

When \(f_7=f_6+1\), invariance of \(F_6\) would give
a three-rank outgoing Hermite gain. Thus the actual one
clock mark already gives \(F_7=F_6+CF_6\), and its \(J\)
read is zero. The required polynomial separation
for the underlying paid gain can also be seen directly:
a pure polynomial representative is anchored at zero,
and the \(X\)-weighted Cauchy equations kill its quotient
by \(X\), at size at most fourteen in all grades used here.

Paid fifth rank and strict growth give \(7\le f_7\le8\) and
\(f_6\ge6\). Thus in the remaining case \(f_7=8\), the
one-rank eighth step and
the [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
give \(F_8=F_7+CF_7\): an invariant \(F_7\) would cost four
new ranks, not one. Suppose that the read line of \(F_7\)
has a generator \(v\) nonzero at two distinct numerical
clocks. Then \(v\) and \(C|_J v\) are independent on \(J\),
so \(\dim\Pi_J F_8=2\). The kernels of this restriction
on \(F_7,F_8\) both have dimension seven, and one contains
the other. Multiplication by \(C\) sends the first kernel
into the second since \(CF_7\subseteq F_8\) and physical
restriction commutes with \(C\). Thus the common kernel
would be an invariant seven-dimensional subspace of \(F_7\).
The same paid outgoing gain would require
\(f_8\ge7+4=11\), a contradiction. This proves numerical
single-clock localization. It does not identify two
physical sites at the same clock.

## 3. The paid mask isolates an individual visible singleton

Let \(M\subseteq J\) be a physical set and take an actual
\(\theta\in E_j\), \(j\le7\), supported on \(M\cup\{t\}\).
Let \(i\in M\) be the only member of \(M\) at its label
\(y_i\), with \(\theta_i\ne0\).
For \(w\in F_7\), if \(w_i\ne0\) the localization just
proved forces \(w\) to vanish at every other actual
member of \(M\). The original test
\[
          0=b^{\mathsf T}\bigl(w\odot (Y\theta)\bigr)
                                  = b_i y_i\theta_i w_i
\]
then isolates the **individual** nonzero coefficient
\(b_i y_i\theta_i\): the extra terminal term is zero
because \(y_t=0\), and the product is paid since
\(Y\theta\in E_{j+1}\subseteq E_8\).
Thus \(w_i=0\), contradiction. More particularly, any
mask with nonzero read at each of its distinct physical
contrast clocks recovers all their original \(F_7\) zero
reads, even in the double sixth-to-seventh step.
A repeated physical label is not individually killed
by this argument.
