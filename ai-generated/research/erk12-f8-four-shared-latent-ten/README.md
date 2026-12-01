# Four genuinely shared old coordinates and a new latent quartic input in 20 physical rows

This changes the six-old architecture of the
[rank-loss F8 comparison](../erk12-f8-triple-shared-rankdrop-eleven).
The forward head and the positive ten-site scalar
rule are unchanged. But the old bank now has
**seven** physical coordinates with actual clocks
\(0,a,b,p,p,t,r\), where
\(a=1/25,\ b=13/100,\ p=13/50,\ t=29/50,\ r=37/50\).
The first three are still signed old pairs. All
four of \(p,p,t,r\) are actual paid scalar rows
and actual old observations; neither \(t\) nor \(r\)
duplicates an old signed row. These are the first
four raw nonendpoint scalar rows, in that order.
There are still eleven raw scalar rows and both
literal endpoint folds:
\(8+6+11-3-2=20\) physical stages.
This gives an exact ordinary method of **order ten**,
not order eleven or twelve.

## A true seventh cubic-unobserved coordinate

Retain the original first five literal old rows of
the comparison. The two rough \(p\) stages retain
their opposite nonzero \(d=Lc-c^2/2\), with positive
half-masses and truly cubic weighted evaluator
\(\ell_p\). On the actual next (sixth) row at \(t\),
solve on the original five old predecessors for
the true reads
\[
 L_t\mathbf1=t,\quad L_tc=t^2/2,\quad
 L_tc^2=t^3/3,\quad L_td=0,\quad L_tc^3=t^4/4 .
\]
The actual \(5\times5\) solve is invertible.
Let \(M_p=\ell_pL-I_p D_R\) and \(M_t=L_t-I_tD_R\).
Their actual scalar action on \(c^3,Cd\) is
independent. The true degree-three decoder below
is used only to identify their model integrals;
the causal solve has no future entry.

Let \(K=X(X-1)\). On the eight distinct
nonendpoint labels use the two true profiles
\(Z_1,Z_2\in(\lambda K P_5)^\perp\) whose
values at \(p,t\) are \((1,0),(0,1)\).
The actual seventh old row at \(r\)
first pays its lower \(\mathbf1,c,c^2,d\)
reads as for \(t\), and on \(c^3,Cd\) it
pays precisely the two required
\((Z_1(r)M_p+Z_2(r)M_t)\) primitive defects.
These are six genuine independent features
on its six already available old rows.
Both new \(t,r\) rows are literally cubic-clean.

The cubic decoder \(D_R\) is interpolation at
the actual coordinates \(0,\ell_p,t,r\).
The true incidence rank of all actual cubics
is **six** on the seven old rows. It becomes
seven on adjoining the real \(c^4\).
Consequently a real old covector \(\mu\)
annihilates every actual length-\(\le3\) input
and has \(\mu(c^4)=1\). It is not a nominal
new scalar coordinate. The verified genuine
fourth excess has rank **three**, but its
leading-clock part has rank only **one**.
Moreover the augmented exact map
\[
                       W\longmapsto (\sigma_W,\mu(W))
\]
has rank **four** on the 16 original fourth
words. Thus the new scalar transmission is
independent even after retaining all true
old decoder deficits. The physical \(r\) row
has \(M_r=Z_1(r)M_p+Z_2(r)M_t+k_r\mu\)
on the complete seven old coordinates;
the code checks the actual equality.

## Actual raw folds and a true nonzero transmitted input

For the remaining five live scalar rows,
use their genuine causal old reads
\(I_y D_R+Z_1(y)M_p+Z_2(y)M_t+k_y\mu\),
with \(k_y=1/7\) at the first unshared receiver
and otherwise zero. No additional scalar
innovations are used in this comparison.
The \(r\) row is its true original solve,
not prescribed through a future latent tap.
This creates an actual primitive difference
\(1/7\) at the first unshared row on the
original \(c^4\), despite zero change on
all actual low cubic rows.
Both original rough \(p\) copies remain
distinct and transmit.

The code computes the entire raw reverse
matrix, original words, and signed transpose.
The three actual normalized negative-old
columns match their corresponding scalars
entrywise. Both scalar endpoint columns
are strictly silent, so their forward
attachments really are the old existing
\(I_0D_F,I_1D_F\) rows.
All five fusions are verified in the literal
primal matrix, adding columns and output
weights. All 20 survivors are strict and
pairwise distinct, and all four shared rows
are actually retained.

An independent literal leaf-graft loop checks
**all 1,205 original conditions through ten**
over the real quadratic field. The first
size-eleven failure is
~~~text
[[][][][][[][][][][]]]
~~~
with exactly nonzero normalized error
(approximately \(-0.00057886812524412\)).
No stronger bound follows from the new rank.

## Replay

Python 3 and SymPy; only the pinned prior
forward/old/scalar source is reused. Set
RK_RESEARCH_DIR to the canonical research
directory if working outside it.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B ingress.py | cmp - ingress.log
SYMPY_GROUND_TYPES=flint python3 -B physical10.py | cmp - physical10.log
sha256sum -c MANIFEST.sha256
~~~
