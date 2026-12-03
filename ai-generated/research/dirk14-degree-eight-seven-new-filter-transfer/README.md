# The actual degree-eight seven-new transfer and its one top scalar slack

This is a conditional rooted transfer for a real degree-eight
decoder fold, **not** an order-fourteen completion. It applies
to a possible \(13+7\) lift of the
[separate thirteen-old bank](../dirk14-thirteen-old-degree-eight-pure-inlet/README.md),
but does not assume its particular old clocks or give any new
weights. The point is to isolate what changes relative to
degree seven before fitting new rows.

## Literal setup and earned grades

Use physical \(c=A\mathbf1\), reflected \(X=1-c\), with the
old rows first and the literal new lower block \(N\).
The old decoder \(D\) reproduces \(P_8(c)\), with kernel
the span \(F_6\) of original old rooted deviations through
size six. Six distinct literal old evaluation rows are pure
through size seven, and their actual output action integrates
scalar \(P_5\) and kills \(F_6\). The old weights are supported
on these copies. For a full stage input \(v\), put
\(P=D(v_o)\), \(f_s=[c^s]P\) and \(Z(v)=v_n-P(c_n)\).
The proposed actual forward fold is
\[
   (Av)_n=J_cP(c_n)+N Z(v)+\sum_{s=6}^8 k_s f_s ,
\]
where \(J_c\) integrates from zero. At each measured old row
the analogous formula holds with its actual three old
coefficients \(\delta_s\) and no \(N Z\). These are literal
actions on arbitrary stage inputs, not extra rooted hypotheses.
Write \(B_c\) for the monic six-site old hull in \(c\);
evaluation of \(B_c P_j\) on new rows will be implicit.

For \(Z_n\) the span of actual residuals of rooted trees
through size \(n\), put \(W_n=Z_n^\perp\).
All new stages are individually pure through size seven:
at each child up to size six the old deviation lies in
\(F_6\); its decoded baseline is its scalar polynomial of
degree at most five, with zero true earlier new residual.
Thus the folded scalar primitive is exact on that input.
This proves the pure root products by induction, without
assuming a later tree holds.

Let \(d=c^3(Ac^2-c^3/3)\), an actual size-seven rooted
combination. Its new part is zero by that purity, as
are the new parts of its true leaf pads \(cd,c^2d\)
at sizes eight and nine. Assume their three old decoded
polynomials are independently \(B_cP_2\), as verified
in the old-only packet. It follows that \(B_cP_2\subset
Z_9\). The original size-ten corolla \(c^9\) gives the
extra monic degree-nine residual, zero at all six old
copies, so \(B_cP_3\subset Z_{10}\). The size-nine scalar
corolla \(c^8\) is reproduced and has no such residual.

## The actual clock and unary remainders

Write \(\ell(v)=[c^8]D(v_o)\).
The clock commutator is the evaluation of
\[
           D(c_o v_o)-cD(v_o).
\]
It vanishes at all six literal old copies. Its coefficient
of \(c^9\) is \(-\ell(v)\), since the first term has degree
at most eight. Thus modulo \(B_c P_2\) it is
\(-\ell(v)B_c c^3\). The exact physical identity is
\(c Z(v)=Z(cv)+[D(c_o v_o)-cD(v_o)]\).
For the reflected clock \(X=1-c\) the commutator sign is
the opposite.

For the unary remainder put
\[
 K_s=D(A_o c_o^s)-J_c c^s,\qquad
 \Gamma_s=k_s-K_s(c_n)=Z(Ac^s),\quad s=6,7,8.
\]
The last equality is the actual scalar-input fold,
so \(\Gamma_s\in Z_{s+2}\) by the original corolla
and a unary root. The polynomial
\[
       U(v)=J_cP-D(A_o v_o)+\sum_{s=6}^8 f_sK_s
\]
vanishes at the six pure-copy evaluations by their
literal arbitrary-input old action. Its degree-nine
coefficient cancels exactly: the \(J_cP\) top is
\(\ell(v)/9\) and \(K_8\) contributes
\(-\ell(v)/9\). Hence \(U(v)\in B_cP_2\).
The actual unary identity is
\[
                    NZ(v)=Z(Av)-U(v)-\sum_{s=6}^8 f_s\Gamma_s .
\]

It follows that both clock and unary shifts hold
from grade nine upward, \(XZ_m,NZ_m\subseteq Z_{m+1}\)
for \(m\ge9\), and hence
\(XW_{m+1},N^\top W_{m+1}\subset W_m\) for \(m\ge9\).
For an input in the span of actual rooted profiles
through size eight, the precise two exceptional
remainders are
\[
 XZ(v)\equiv+\ell(v)B_c c^3,\qquad
 NZ(v)\equiv-\ell(v)\Gamma_8\pmod{Z_9}.
\]
They involve one and the same actual old functional
\(\ell\), not two freely added high directions.
In particular neither degree-seven transfer at
\(W_9\) into \(W_8\) may be imported unconditionally.

## The single degree-five adjoint slack

Assume a hypothetical ordinary order-fourteen method
in the stated fold. For any original size-\(n\) rooted
profile \(v\), and any \(j\ge0\) with \(n+j+1\le14\),
the actual unary and leaf-padded weight comparisons give
\[
       b^\top X^j A v = b^\top X^{j+1}v/(j+1).
\]
This is the original scalar integration-by-parts relation
between the two rooted densities. It holds for linear
combinations of profiles in this size budget.
Let \(w\) be the true new weights and put
\[
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1),\qquad
 m_{s,j}=\sum_{\rm old} b_iX_i^j\delta_{s,i}
                      +\sum_{\rm new} w_iX_i^jk_{s,i}.
\]
Substitution into the actual original identity yields
\[
 0=D_j^\top Z(v)
   +b^\top\left(X^jJ_cP-X^{j+1}P/(j+1)\right)
   +\sum_{s=6}^8 f_s m_{s,j}.
\]
The polynomial in parentheses has continuous integral
zero because it is a constant multiple of the
derivative of \(X^{j+1}J_c P\) with zero endpoints.
Its degree is at most \(9+j\).

For \(0\le j\le4\), scalar degree thirteen already
pays that term. Testing the actual scalar children
\(c^6,c^7,c^8\) makes \(m_{s,j}=0\);
the biggest true tree budget here is \(8+2+4=14\).
Thus \(D_j\in W_{13-j}\) for \(0\le j\le4\).

At \(j=5\), both \(m_{6,5},m_{7,5}\) are still
ordinary paid tests (true orders thirteen and fourteen;
their scalar polynomials have degree at most thirteen).
But \(m_{8,5}\) is not an original order-fourteen
moment. Put \(e_{14}=b^\top c^{14}-1/15\); the
equivalent \(X^{14}\) error is the same by the lower
scalar moments. The actual degree-fourteen coefficient
of the parenthesized expression at \(j=5\) is
\(-5\ell(v)/18\). Consequently for every actual
rooted input of size at most eight,
\[
               D_5^\top Z(v)=-\tau\,\ell(v),
         \qquad \tau=m_{8,5}-\frac5{18}e_{14}.
\]
This is the **single** original top slack. It is not
an automatic ordinary order-fifteen comparison or
a claim that \(D_5\) itself lies in \(W_8\).
On the concrete appended old banks \(\ell(d)\ne0\);
the slack is therefore potentially detectable even
on the genuine size-seven defect input. Setting it
zero in a construction would be an additional choice
to verify, not a theorem assumption one can silently omit.

The replay independently checks the polynomial degree
ledger, the integration-by-parts coefficient and signs,
and the two top cancellations. No late scalar fit or
new rows are used.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
