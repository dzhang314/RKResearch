# Two first-seed labels leave a four-to-six-row physical bank

Let an original strictly explicit 25-stage Runge–Kutta
tableau have ordinary rooted order sixteen over a field
with \(16!\ne0\). Use \(F_j,E_j,L_j\) at rooted grade
(size minus one), \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
and \(s=Nb-yb,\ d=2N(yb)-y^2b\).
Suppose \(f_8=9\), and exactly two numerical labels
occur on the original physical nonzero \(s_i\).
Let \(a\) be the label whose last physical first-seed
site occurs earlier, and \(b\) the other label.
Here \(a,b\) name reflected clocks, not the output vector.
Write \(s_a,s_b\) for the two separate physical
fibre rows, and let \(S\) be their joint support.

Then \(4\le |S|\le6\), and the actual backward head
may be chosen with support strictly before the first
completed first-seed fibre:
\[
 N s_a=h,\qquad N s_b=-h+\kappa s_a,\qquad
 L_j=K s_a+K s_b+hK[Y]_{\le j-2}(y)\quad(2\le j\le6).
\]
The sum \(Ns=\kappa s_a\) need not vanish.
If the one available nonclock pure advance above
\(F_5\) is at \(F_6\), then \(|S|=4\).
If it is at \(F_7\), the only possibility beyond
four sites is \(3+3\) physical sites.
If the original terminal is literal and \(|S|>4\),
then its true weight is \(1/72\).
These are necessary conditions, not a two-label
exclusion.

## 1. The original clock and transpose components

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(\dim L_j=j+1\) through six and equality
with the original two-seed flag there.
The [numerical no-plateau argument](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md#1-paid-numerical-ranks-with-the-no-plateau-argument)
depends only on the nonzero first seed, not
its label count: any plateau through \(E_{13}\)
would make an invariant annihilator containing
\(d\), and hence \(yb\), contradicting mass.
Thus \(E_j^\perp=L_{14-j}\) for \(8\le j\le14\).

Let \(U=K s_a+K s_b=L_1\) by the first actual
mark and the two distinct labels.
This invariant space is the full invariant
part of \(L_2\): a larger invariant part
would give an outgoing gain of at least
two into the rank-four \(L_3\).
The same
[one-mark and reverse-gain arguments](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md#2-the-invariant-part-of-the-low-original-flag)
apply to this nonzero-first chart. Every
\(L_j\) for \(2\le j\le6\) is noninvariant,
and the flags through \(L_6\) are the
successive marks of \(L_2\).
In the ambient quotient by \(U\) the
extra \(L_2\)-line therefore has at least
six distinct nonzero numerical components.

The actual \(Ns_a,Ns_b\) are in \(L_2\)
with opposite coefficients modulo \(U\),
since \(Ns\in L_1\). The coefficients are
nonzero: otherwise \(U\) would be invariant
under both \(N\) and \(Y\) and contain both
original seeds, making the actual two-seed
flag at index two equal \(U\), contrary to
its rank three.
Normalize an extra \(L_2\)-representative
to vanish at the two original finishing
sites, by subtracting appropriate multiples
of \(s_a,s_b\). The row \(Ns_a\) vanishes at
both finishing sites by strictness. Thus
its two invariant coefficients in that
representation are zero; we may take
\(h=Ns_a\), which is supported strictly
before the last physical \(s_a\)-site.
Finally \(Ns\) vanishes at the last physical
\(s_b\)-site, so its invariant coefficient
there is zero. This gives the stated
physical identities and no stationarity
assumption.

## 2. Earn the number of physical sites

For \(w\in F_5\), the actual \(sw\) belongs
to \(E_9^\perp=L_5\), by \(s\in E_{14}^\perp\)
and the pure product test of grade \(5+9=14\).
Its possible quotient \(h\)-polynomial has
degree at most three. It must vanish on the
at least four quotient clocks outside \(a,b\).
Thus \(sw\in U\), so the literal \(F_5\)
trace is uniform on each original first-seed
fibre. The scalar columns are uniform too.

The true pure increases from \(F_5\) to \(F_8\)
are each at least one and total at most four,
by the paid grade-five lower bound.
Moreover each true mark space \(F_j+YF_j\)
gains at least one for \(5\le j\le7\), by
the paid forward outgoing gain. So there is
at most one additional nonclock vector among
these steps. The two-clock uniform trace and
the \(Y\)-hull of that single vector have
joint trace dimension at most four on \(S\):
on this actual physical bank \(Y\) satisfies
\((Y-a)(Y-b)=0\).

Since the original \(L_2,\dots,L_6\) are
noninvariant, their dual \(E_{12},\dots,E_8\)
are noninvariant. Each true numerical advance
through \(E_{13}\) is thus
\(E_{j+1}=E_j+YE_j\), by the exact one-rank
dimensions. Therefore \(E_{13}|_S\) is the
\(Y\)-hull of \(E_8|_S\), and has rank at most
four. Its rank is exactly \(|S|-2\) because
its full annihilator \(U\) is already supported
on \(S\). The two separately zero signed
pools of \(s\) (use its constant and linear
clock moments) each require at least two
physical sites. Thus \(4\le|S|\le6\).

If the only double step is into \(F_6\), then
\(E_7|_S\) already contains the full \(Y\)-hull
of the one extra direction and is therefore
\(E_{13}|_S\). On \(S\) this trace is totally
isotropic for the nondegenerate diagonal
form of the \(s_i\), since
\(E_7\odot E_7\subseteq E_{14}\).
Hence \(|S|-2\le\lfloor |S|/2\rfloor\),
giving \(|S|=4\).

If the only double step is into \(F_7\),
its trace is the uniform space plus at most
one vector \(v\). Pairing \(v\) with either
linear fibre indicator gives the separately
zero signed mean on that fibre.
On a two-member fibre this makes \(v\)
uniform there. If \(|S|=5\), the only
possible nonuniform trace is then on a
three-member fibre; subtracting the two
uniform components localizes it there.
Isotropy of \(E_7|_S\) forces that localized
three-member trace to have rank at most
one, so it is uniform too, a contradiction
to \(\dim E_{13}|_S=3\).
If \(|S|=6\) with a two-member fibre,
the \(Y\)-hull can add a varying trace
only on the other fibre, leaving rank at
most three rather than four. Thus six
sites in this step require \(3+3\).

Finally if \(e_t\in E_8\), the paid literal
double jump gives true \(f_5,f_6,f_7=5,6,7\),
so \(W=F_7+YF_7\) is uniform on the first
seed fibres and has rank at least eight.
The actual terminal has \(b_t\ne0,\ y_t=0\)
and \(s_t=0\). Its distinguished pure
component in \(e_t=P(c)+w_t\) is uniform on
these seed fibres too. If \(|S|>4\), the
full \(E_8\) trace cannot be uniform (its
\(Y\)-hull has dimension \(|S|-2>2\)).
Consequently the uniform subspace of \(F_8\)
has rank exactly eight, is \(W\), and contains
\(w_t\). All \(W\)-reads at the literal \(t\)
are zero by the actual \(F_7\) product
and the mark. Thus \(P(1)=1\), and the
[anchored terminal kernel computation](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md#2-the-actual-terminal-pure-model-fixes-the-triple-mass)
gives \(P(1)=72 b_t\) using the genuine
output moments. This last use of the kernel
does not import the quadratic chart's
seed or reverse-rank assumptions.
