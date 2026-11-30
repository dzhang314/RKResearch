# Exact scalar attachment to the literal-copy overlap prefix

This supplies one real algebraic 14-site scalar quadrature,
all physical weight and old-bank guards, and attachment to
all five diffuse amplitudes of the
[seven original causal reverse rows](../dirk14-eight-old-literal-copy-overlap-seven/README.md).
It does not complete the five remaining causal rows or
make any ordinary order-fourteen DIRK claim.

## Real geometry and exact moments

Use reflected \(X=1-c=sY\) with \(s=-1\). The new \(Y=1\)
coincides with the actual integrated old forward copy
at \(a=1-s=2\). The old origin is \(X=1\); the new reverse
terminal is \(X=0\), distinct from every old copy.
On the five existing live off-copy proper contacts put
\(X_i=-Y_i\), and denote their actual amplitudes by \(h_i\).
All are exterior \(X_i<-1\). Let \(L_5\) be their monic
hull.

Use the positive **reference integration weight**
\(W(X)=X(1-X)(X+1)\) on \((0,1)\), not a positive-weight
assumption on the final signed quadrature.
For \(q\in P_4\) prescribe the exact moment functional
\[
       \mathcal M(q)=\sum_i
             \frac{-X_i}{h_i L_5'(X_i)} q(X_i).
\]
The five-by-five positive Gram uniquely determines
\(T_0\in P_4\) with \(\int_0^1 WT_0q=\mathcal M(q)\).
Let \(J_6\) be the monic degree-six polynomial orthogonal
to \(P_5\) for \(W\), obtained by the same exact rational
Gram calculation. Put
\[
                        T=T_0+10^{26}J_6.
\]
The five literal identities for \(T\) are checked in the
actual seventh-clock quadratic. The leading coefficient
\(\gamma=10^{26}\) is exact. Six pairwise disjoint rational
brackets in \((0,1)\) have true opposite signs for this
\(T\), independently of isolation of the reference
polynomial; outward enclosures also prove its derivative
nonzero on the selected small brackets.
These six simple roots account for all roots of \(T\).
The least has \(X\) near \(0.0674580076894\); use it as
the second old nonzero copy's reflected label \(x_{\rm old}\).
The other five roots are the remaining new proper clock
labels. They are disjoint from \(0,1,s\) and all five
previous contacts.

## Literal scalar weights and old coordinates

The fourteen distinct numerical labels have monic hull
\[
             \Omega=X(X-1)(X-s)L_5 T/\gamma.
\]
At each label \(x\) use the ordinary cardinal-integral
weight \(M_x/\Omega'(x)\), \(M_x=\int_0^1\Omega/(X-x)\).
These are exact on \(P_{13}\) by polynomial interpolation.
Every mass is verified nonzero on the same selected real
root boxes. Split the mass at the overlap \(s\) into two
equal live physical weights, one on the actual old decoder
copy and one on the prescribed new reverse row. There
are fifteen live physical weights in this attachment,
not fifteen distinct numerical sites.

Let \(B=X-X_{\rm old,1}\) times the other two old reflected
copy factors, i.e. \(B=(X-1)(X-s)(X-x_{\rm old})\).
Let \(K\) be the monic hull of the ten proper new labels
away from the overlap. At a prescribed contact \(X_i\),
test the moment equation with \(L_5/(X-X_i)\) to obtain
\[
                M_{X_i}=\frac{X_i}{\gamma h_i},
       \qquad (b_Lh)_i=\frac{1}{\gamma B(X_i)K'(X_i)} .
\]
There is no extra barycentric mass term. This is a
true scalar identity used for the published amplitudes,
not an interval equality test. On the five new filler
labels the same formula defines the required remaining
\(h_i\), without claiming their chronological primitive
reads have been met. The formula makes the actual
weighted marks \(H\) annihilate the needed \(BP_7\);
the local \(G\) uses the overlap root and annihilates
the entire old cubic band separately.

The true old forward bank has scale \(a=2\) and ratio
\((1-x_{\rm old})/2\). All seven exact pole factors are
strictly guarded there. The replay evaluates its actual
eight matrix rows and decoder from the rational-function
data and checks both copy laws, all row sums and
triangularity. Put the largest filler root in the
earliest new forward position for this scalar fixture:
the true restore divisor \((B_c^2)'(1-x)\), on the
forward old hull \(B_c\), is strictly nonzero.
The original one-column restore would modify only the
last physical reverse row, not any paid prefix row.
None of the scalar geometry or pole guards supplies
causal solutions at the missing rows.

## Replay

With SymPy and python-flint, from this directory:

    python3 -B attach.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the sibling seven-row packet and the repository's
eight-old bank JSON. Exact identities use rational and
quadratic arithmetic; Arb is used only for outward root,
sign, and pivot guards and independent enclosures.
