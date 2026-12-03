# Width 25 at eighth pure rank nine: the original backward slack and terminal axis

Let \(K\) be a field with \(16!\ne0\) and consider an original
strictly explicit width-25 ordinary order-sixteen tableau with
\(f_8=\dim F_8=9\). This note earns a structural census,
not an exclusion. In particular it does not apply a
full quadratic-band theorem to a seven-dimensional
annihilator containing an extra row.

Use grades equal to rooted size minus one. Let \(t\) be
the literal last physical row, \(c=A\mathbf1\),
\(C=\operatorname{diag}(c)\), \(y=1-c\), \(N=A^T\).
Write \(s=Nb-yb\) for the first reverse seed and
\(d=2N(yb)-y^2b\) for the quadratic seed. Let \(B_n,L_n\)
be the original two-seed and monomial reflected flags.
The existing stage lower bound excludes width 24, so
\(b_t\ne0\): a zero terminal output would let the original
strict physical prefix preserve every order equation.
This crop does not assert \(c_t=1\).

The paid midpoint gives \(\dim E_8=18\), hence
\(\dim E_8^\perp=7\). The paid fifth rank and strict growth
give \(7\le f_7\le8\) and \(\dim E_7=f_7+8\).
The original reverse payments are
\(L_n\subseteq E_j^\perp\) at \(j+n+2\le16\);
the flags increase by at least one per index in these
windows and \(B_n\subseteq L_n\). These are true monomial
reflected flags over the coefficient field, not realized
after solving for a new tableau.

## 1. Nonzero first seed

If \(s\ne0\), \(\dim B_6\ge7\), and the degree-eight
annihilator bound forces equality. Paying the same growth
from every earlier index gives
\[
            B_n=L_n,\quad \dim L_n=n+1\quad(0\le n\le6),
                   \qquad L_6=E_8^\perp .
\]
The live terminal axis satisfies \(e_t\in E_8\) **if and
only if** \(c_t=1\) in this branch. Indeed \(s_t=-y_t b_t\)
because of the strict terminal transpose; if this is
nonzero, the full annihilator does not kill \(e_t\).
If \(c_t=1\), every generator of the original monomial
flag is zero at \(t\), and both actual forward operations
of that flag (\(N\) and the reflected clock) preserve
the terminal-zero condition. The full annihilator then
kills that literal axis, without requiring \(s=0\).

Let \(u\) be the number of distinct original labels on
physical \(s\ne0\) rows. The weighted powers
\(s K[X]_{\le n}(y)\) lie in \(L_n\).
For \(3\le u\le6\), the completed rank-\(u\) hull at
\(n=u-1\) equals \(L_n\), so it is clock-invariant.
Its paid outgoing gain costs \(\lfloor(n+2)/2\rfloor\ge2\)
at the one-dimensional step into \(L_{n+1}\), a contradiction.
For \(u=7\), \(L_6\) would be invariant, giving
\(\dim L_7\ge11\) against \(L_7\subseteq E_7^\perp\)
of rank at most ten. This does not require a terminal
debit. Hence \(u=1,2\) or \(u\ge8\); the low two cases
are not excluded here.

With \(u\ge8\) there is the full **first**-seed band,
not a quadratic-only band:
\[
                         E_8^\perp=s K[X]_{\le6}(y).
\]
Moreover \(d\in L_1=sK[X]_{\le1}(y)\), so its original
physical vector is \(s(\alpha+\beta y)\) for some scalars.
There is a sharp higher numerical cutoff:
\[
 E_j^\perp=sK[X]_{\le14-j}(y),\qquad E_{j+1}=E_j+CE_j
                                    \quad (8\le j\le14).
\]
Every displayed weighted power annihilates at
\(j+(14-j)+2=16\). The next clock mark of the top
polynomial separates from the old band on at least
eight actual numerical seed labels. Hence the clock
advance gives one new numerical dimension, and the
next still-paid annihilator band permits at most one.
In particular \(E_{15}\) is the full physical space.
No assertion about the lower pure ranks follows only
from this cutoff.

## 2. Zero first seed and \(\dim L_6=6\)

If \(s=0\), the live terminal forces \(y_t=0\), hence
\(c_t=1,d_t=0\); every \(L_n\) is terminal-zero. In the
rank-six case \(B_n=L_n\) has exact rank \(n\) through
six. Thus the paid one-site exclusion applies to \(d\),
with the actual reverse clock escapes at indices two
and three and the original monomial/two-seed equality.
If the number \(v\) of distinct quadratic seed labels
is between 2 and 5, the completed \(d\) band equals
the corresponding \(L_v\), and outgoing Hermite again
charges at least two at a one-dimensional step.
If \(v=6\), outgoing Hermite would give \(\dim L_7\ge10\).
But \(e_t\notin E_7\) by the paid clock-one endpoint
theorem, so its terminal-zero part has rank at most
\(25-\dim E_7-1\le9\). Hence \(v\ge7\), and
\[
                           L_6=dK[X]_{\le5}(y).
\]
This is still **strictly smaller** than \(E_8^\perp\).

The terminal-axis alternatives must be kept distinct:

* If \(e_t\notin E_8\), the kernel of evaluation at \(t\)
  on \(E_8^\perp\) has rank six. It equals \(L_6\), hence
  all degree-eight annihilating rows that actually
  vanish at \(t\) are supported on the quadratic seed.
  This is exactly a terminal-zero cover, not a full
  grade-eight cover. For instance the three original
  rows \(dw,ybw,y^2bw\) of \(w\in F_5\) annihilate \(E_8\)
  at the standard paid costs and do vanish at \(t\).
  They do have the original polynomial fits of degrees
  five/four after the usual clock-mark comparison.
  Also \(e_i\in E_8+Ke_t\) for every \(d_i=0\);
  this does not put every such axis itself in \(E_8\),
  or make its individual \(F_7\) read vanish.
* If \(e_t\in E_8\), every row of \(E_8^\perp\) is
  terminal-zero. There is an **additional terminal-zero
  row direction** beyond \(L_6\). Its physical support
  is not earned from this rank calculation, and the
  preceding terminal-zero cover is not available.

If \(v=7\), the invariant seven-dimensional weighted
hull lies in \(L_7\) whether or not \(L_7\) is exactly
that hull. Its outgoing gain forces \(\dim L_8\ge11\);
the terminal-zero \(E_6^\perp\) bound gives
\(11\le25-(f_6+7)-1=17-f_6\). Thus \(f_6=6,f_5=5\).

## 3. Zero first seed and \(\dim L_6=7\)

Now the full annihilator is \(L_6\) and is terminal-zero,
so \(e_t\in E_8\). One cannot use the six-dimensional
quadratic fit as if it were all of that annihilator.
The ranks of \(L_n\) are between \(n\) and \(n+1\)
through index six, the excess is nondecreasing in \(n\),
and \(L_1\) is exactly the quadratic seed line.
Hence the sole excess begins at some index \(2,\ldots,6\)
and remains thereafter. This is a census for the
monomial flag; no equal index for an excess of \(B_n\)
is asserted.

If the quadratic label count \(v\) is 4 or 5, the
invariant rank-\(v\) completed \(d\)-hull lies in \(L_v\).
Outgoing gain into \(L_{v+1}\) gives dimension at least
\(v+3\), above its cap \(v+2\).
If \(v=6\), the gain \(6+4\) into \(L_7\) again exceeds
the terminal-zero rank cap nine. Thus \(v=1,2,3\) or
\(v\ge7\). For exactly seven labels the same invariant
subspace \(L_7\to L_8\) argument as above gives
\(f_6=6,f_5=5\). If \(v\ge7\), the usual \(dK[X]_{\le5}(y)\)
has rank six in the full \(L_6\), but its seventh direction
is not classified by this argument.

All branch statements use the same original physical
terminal and true reverse order budgets. No branch is
asserted impossible merely from its labels or from
the existence of an extra reverse direction.
