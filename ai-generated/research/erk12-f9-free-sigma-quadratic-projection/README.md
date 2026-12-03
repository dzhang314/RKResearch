# A freely moving ninth clock with two preserved primitive contacts

This is an exact real **forward-bank** construction. It is not an
ordinary RK order assertion and does not improve a stage bound.
The independent parameter is the literal ninth clock \(\sigma\);
it need not equal the old value \(L_1/L_0\). The old linear
projection, including its fixed-centre vetoes, is a separate chart.

## Construction and guards

Start with the normalized variable dense-five \(F_8\) from the
pinned [real dense-six forward construction](../erk12-f11-real-dense-six-three-contacts).
Use its original source pivots, \(\Theta\notin\{0,2\}\) and
\(v\notin\{0,2\}\), and require that its actual size-six source
space is the three-dimensional \(\ker\Lambda\) inside
\(X(X-1)\mathcal P_3\), as in the original variable dense-five bank.
Here \(v=\Theta a\), and
\[
 a={12\Theta^2-45\Theta+40\over15(\Theta-2)^2},\quad
 b={2\over\Theta},\quad
 \omega={v^3(3v^2-15v+20)\over16},\quad
 \Lambda(f)=f(a)-\omega f(b).
\]
Let \(D_8\) be the original degree-four decoder, \(I_u f=\int_0^u f\),
\(Q_0=X^2(X-1)^2\), and \(L_j=\Lambda((Q_0 X^j)')\).
Preserve the literal origin and normalized old horizon \(1\).
Choose \(\sigma\notin\{0,1\}\), and put
\[
 \begin{split}
 d&=\sigma L_0-L_1,\qquad
 a_*={\sigma L_1-L_2\over d},\\
 P&=[Q_0(X-\sigma)(X-a_*)]',\qquad
 P(\sigma)=Q_0(\sigma)(\sigma-a_*).
 \end{split}
\]
This branch requires \(d\ne0\) and \(a_*\ne\sigma\).
Indeed
\(\Lambda(P)=L_2-\sigma L_1+a_*(\sigma L_0-L_1)=0\);
the two primitive contacts \(I_1P=I_\sigma P=0\) are literal
factor zeros, not extra order assumptions. If \(d=0\), instead use
\(P=[Q_0(X-\sigma)]'\); then \(\Lambda(P)=0\) and
\(P(\sigma)=Q_0(\sigma)\ne0\), even when \(L_0=L_1=0\).
If \(d\ne0\) but \(a_*=\sigma\), the projective family
\([Q_0(X-\sigma)(rX+s)]'\) has no usable correction: the
annihilation relation forces \(s=-r\sigma\), so every admissible
correction has value zero at \(\sigma\). No impossibility
for other corrections or heads follows from this guard.

Append row \(A_9=I_\sigma D_8\), using literal indices \(1,\ldots,9\),
and extend the decoder to arbitrary physical inputs by
\[
 D_9=D_8+\frac{P}{P(\sigma)}
       (e_9^{\mathsf T}-\operatorname{ev}_\sigma D_8).
\]
Pad the old rows/decoder by a zero ninth coordinate. This is
strictly explicit. The correction preserves the old evaluation
and old primitive at 0 and 1 and gives both literal identities
at \(\sigma\); these are row-vector equalities on every input.
The bush input of size one shows that the appended clock is
indeed \(\sigma\). Since the new row integrates the correct
old decoder on every tree of size at most five, its literal
stage profile is exact through size six. The added decoder term
therefore vanishes on every original input through size five.
The new decoder is generally degree five, but is still **true
only through five** here.

For a size-six tree \(t\), write its original nominal derivative
as \(g_t X^5\). Its real size-six source is changed from
\(h=g_tX^5-D_8\Phi_t\) to \(h-h(\sigma)P/P(\sigma)\).
This is the projection of the actual three-dimensional old
source with one-dimensional kernel \(\mathbb RP\).
Consequently the new actual size-six source is precisely
\[
 H_9=\ker\Lambda\ \cap\ X(X-1)(X-\sigma)\mathcal P_2
\]
and has rank two. Its primitive values at 1 and \(\sigma\)
are unchanged from the respective integrals of the old source.
For the same reason the two elementary contact rows really are
available to all eligible bottom trees whose immediate children
have size at most five. No truth through size six for the full
decoder, or later rank reduction, is assumed.

## Exact rational instance and replays

At \(\Theta=5/2,\ \sigma=1/2\), the literal opening has
\((L_0,L_1,L_2)=(1/27,2/27,32/405)\) and \(a_*=34/45\).
All nine rows are distinct, strict, and rational. The scripts
recompute the literal tableau and decoder, prove the three
arbitrary-row evaluation and primitive identities exactly, and
use two independent tree enumerations. Both confirm all 17 true
dense-five reads, all 37 actual low profiles at the contacts,
physical ranks 8 and 9 through grades five and six, size-six
source rank two, the joint safe size-six/seven source rank four,
and rank two of the pair of actual primitive means.
These last safe-rank/mean statements are for the printed
rational instance, not every admissible parameter.

Run with Python 3, SymPy and python-flint, with RK_RESEARCH_DIR
pointing to the canonical research directory for out-of-tree use:

    sha256sum -c MANIFEST.sha256
    python3 -B build.py | cmp - verify.log
