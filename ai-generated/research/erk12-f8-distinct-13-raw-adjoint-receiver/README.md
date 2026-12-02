# Actual fourth-receiver obstruction for the distinct two-contact dense \(F_8\) splice

In the [13-distinct-suffix layout](../erk12-f8-distinct-13-raw-adjoint-high)
there is no irredundant ordinary-order-twelve construction.
This entry completes that scoped architecture by the original
receiving equations, even when any raw output weights vanish
or have either sign. It does not apply when two raw suffix
histories share a clock, when the genuine forward size-seven
space is smaller, or when output is put on rough forward rows.
No unrestricted stage bound is used or claimed here.

We first reduce the true finite adjoint words to two scalar
families. Their first four nonzero-clock receiver equations
then force a collision or a positive moment contradiction.

## The first real origin and the actual second cofactor

Retain \(P,N,r_i,W_w,f_w,q_w\) and \(S\) from the preceding
high result. It gives \(q_{M\varnothing}=0\), so on
regulars \(M\lambda=\lambda T\).
A regular row with zero output weight and a zero row in
\(M\) corresponds to an unused primal stage: no later
primal row can read it, and it has zero output weight.
The two folded columns of \(M\) are zero, so they do
not enter any of the following actual receiver reads.

The first regular must have nonzero weight, or it is
unused. The identity \(M\lambda=\lambda T\) forces its
clock to be zero. This is a separate live scalar origin
in reverse time, not either of the two folds. The next
regular has nonzero clock by distinctness and must also
have nonzero weight: otherwise its only possible true
tap from the origin is zero by the same first identity,
making it unused. Work on the ten nonzero regulars
after this live origin.

Every actual word's cofactor vanishes at the origin:
a nonempty word in \(M,C_T\) and its nominal model
have zero value there. Thus \(S\subset T\mathcal P_4\).
If \(S=T\mathcal P_4\), the proof for a root at a live
regular in the preceding high result, with \(\mu=0\),
gives exactly its last-two contradiction. That argument
uses only this \(S\), not a nonzero first cofactor.
Hence \(\dim S\le4\).
For the actual length-two word \(M C_T\lambda\) write
its cofactor as \(T D_*(T)\), where \(\deg D_*\le1\).
At the first nonzero regular, its left input sees only
the prior origin and is zero, but its nominal target
is \(\lambda_i T_i^2/2\ne0\). So \(D_*\ne0\).
Its three further genuine clock marks give
\(T D_*\mathcal P_3\subset S\), a four-dimensional
space. Therefore \(S=T D_*\mathcal P_3\).

Let \(N_{10}\) be the hull on the ten nonzero regulars
and \(\rho_i=1/(P(T_i)N_{10}'(T_i))\).
The factor \(T\) just cancels the \(T_i\) in \(N'\)
at these sites. The new scaled clock \(Y=T/t\),
with \(t\ne0\) the first nonzero regular clock,
makes its first value 1. Scale the actual \(M\)
by \(1/t\) and define \(\mathcal L\) on nonzero
regular coordinates by conjugating this restricted
matrix by the diagonal \(\rho\). Here conjugating
means \(\mathcal L f(i)=\rho_i^{-1}\sum_j
(M/t)_{ij}\rho_j f(j)\). Set \(G_i=\lambda_i/\rho_i\).
Use \(D_*\) in the scaled coordinate, normalized to
be the discrepancy \(\mathcal L(GY)-G Y^2/2\).
All nominal inputs \(G Y^m\) with \(m\ge1\) and
all of the represented defects vanish at the omitted
origin, so this restriction does not erase a tap that
contributes to these particular equations.

From the original envelope and \(TD_*\mathcal P_3\),
the exact physical word reads include
\[
 \begin{split}
 \mathcal L(GY^m)&=G Y^{m+1}/(m+1)+D_* B_m(Y),
       &1\le m\le4,&\quad \deg B_m\le m-1,\quad B_1=1,\\
 \mathcal L(D_* Y^j)&=D_* K_j(Y),
       &0\le j\le2,&\quad \deg K_j\le j+1.
 \end{split}
\]
The second row applies \(\mathcal L\) to genuine
marked differences of the size-two adjoint word and
its pure model. If \(D_*\) is affine of degree one,
the degree bounds follow by dividing by \(T D_*\).
If \(D_*\) is constant, mark the given actual word
through length five before reading its degree in
\(S=T\mathcal P_3\); this gives the same bounds.
These are not identities for hypothetical inputs not
paid by the rooted order.

The first four nonzero regulars must have
\(D_*(Y_i)\ne0\). Otherwise take the first root
among them. The three actual \(D_*,YD_*,Y^2D_*\)
primitive reads vanish there; at most three earlier
nonzero-clock labels, all with \(D_*\ne0\), force
all their taps to vanish by Vandermonde.
If the row has nonzero mass, its actual \(GY\)
primitive then cannot pay the nonzero nominal
\(G_iY_i^2/2\) at the root. If it has zero mass,
the first primitive identity forces its sole
remaining possible origin tap to vanish, making
it unused. Thus no root is divided out on these
first four rows.

## The actual four receiving equations

For the first four nonzero regulars put
\(R_i=G_i/D_*(Y_i)\), and write \(L_{ij}\) for the
true rescaled tap \(\mathcal L_{ij}D_*(Y_j)/D_*(Y_i)\).
Then the foregoing equations are precisely
\[
 \sum_{j<i}L_{ij}R_jY_j^m
   =R_iY_i^{m+1}/(m+1)+B_m(Y_i),\qquad
 \sum_{\ell<i}L_{i\ell}Y_\ell^k=K_k(Y_i).
\]
At the first value \(1\), whose mass is live, they
give \(R_1=-2,\ B_m(1)=2/(m+1),\ K_j(1)=0\).

Write the next three distinct nonzero clocks as
\(s,z,w\). The following two cases cover all mass
patterns at those rows. In both cases the fourth
mass ratio is used only as an *unknown*, with zero
included. For clarity define \(F,G\) to be the
remaining original \(m=3\) and \(k=1\) residuals,
respectively (actual minus target except where the
first residual is explicitly negated below), after
solving the \(m=1,2,\ k=0\) reads.

**Second weight zero.** Then \(L_{21}=-1/2\),
\(B_m(s)=1,\ K_j(s)=-1/2\). If the third weight is
also zero, its \(m=1,2\) reads require \(B_2(z)=1\);
the nonconstant affine \(B_2\) would force \(z=s\).
Otherwise the actual third pure reads give
\[
 R_z=-2(z-s)/[(s-1)z^2(2z-3)] .
\]
The denominator \(2z-3\) cannot be zero before
this division: the original numerator then
requires \(z=s\). The fourth's first three donor
reads determine its taps on \(1,s,z\): the two
pure reads fix the taps to the two live labels,
and \(K_0\) fixes its remaining tap to \(s\).
With the first residual taken as target minus
actual and \(A=R_w\), their independent compatibility
determinant \(G_A F-F_A G\) is
\[
             \frac{w^2(s-w)(w-z)^2(w-1)}{4(2z-3)} .
\]
It is nonzero for the four distinct nonzero clocks.
All factors follow from the original chronological
four rows in the exact replay.

**Second weight live.** Put \(K_0(Y)=k(Y-1)\).
Its first pure primitive gives
\(R_s=-2(2k(s-1)+1)/s^2\ne0\).
If \(k=0\), the first two rows have \(G Y^2=-2D_*\).
The true \(B_2=2Y/3\) and \(K_0=0\) propagate this
identity on every next nonzero regular: apply
\(\mathcal L\) to the earlier equality and use
the two actual target identities. This step works
even at a later root of \(D_*\) or a zero mass.
If \(k=1/2\), the same argument instead propagates
\(GY=-2D_*\) from \(B_1=1\) and \(K_0=(Y-1)/2\).
In either case \(GY^m=-2D_*\) identically on the
ten nonzero regulars, with \(m=2\) or \(1\).
Multiply by the true cardinal factor and test
with \(P(T)\). The scalar rule gives
\[
 I_1(T^mP^2)=\sum_i\lambda_iT_i^m P(T_i)^2
    =-2t^m\sum_{\rm nonzero\ reg}
              D_*(T_i/t)P(T_i)/N_{10}'(T_i)=0.
\]
The origin and contacts vanish in this sum and
its last polynomial has degree at most three.
But the integral is strictly positive, with
either sign of \(t\) allowed. Thus \(k\ne0,1/2\).

Put \(B=(2k-1)z-3ks\) and
\(N_*=(2k^2s+2ks-2k+1)z-2k^2s+ks\).
The actual third compatibility is
\(R_z z^2 B=2N_*\), **including when the third
mass is zero**. If \(B=0\), substitution into
\(N_*\) gives
\(2ks(k+1)(3ks-2k+1)/(2k-1)\).
Its vanishing forces \(z=s\) or \(z=1\);
hence \(B\ne0\).
The fourth's actual \(m=1,2,\ k=0\) donor block
on the first three rows has determinant
\[
 -8k^2(2k-1)(z-s)(s-1)(z-1)/(zB)\ne0 .
\]
Solving it and evaluating the two original remaining
residuals gives
\[
 F_A G-G_A F=
       \frac{k s w^2(s-w)(w-z)^2(w-1)}{4B}.
\]
This is again nonzero, without dividing either
the third or fourth scalar mass. Thus also the live
second branch is incompatible with physical row four.

This closes the distinct 13-raw-slot splice with
no unused stages. It does not treat physically
repeated raw labels as one history and does not
rule out a 19-stage construction whose true
source/attachment hypotheses are different.

## Replay

Run **python3 -B verify.py** and **sha256sum -c MANIFEST.sha256**.
The exact replay forms the original chronological row
systems, solves only the displayed guarded donor blocks,
and checks both elimination factors and singular pivots.
The actual rooted degree and positive integral arguments
are supplied above; no numerical fit or Lean claim is made.
