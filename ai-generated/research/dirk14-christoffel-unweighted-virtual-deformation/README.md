# Unweighted virtual copy: an exact conditional physical deformation

Use the [literal ten-old Christoffel bank](../dirk14-christoffel-virtual-old-audit/README.md)
and its degree-five decoder \(D\). This is a conditional
result about order-preserving deformation, not an existence
claim. In particular the hypotheses do not provide a
real order-fourteen completion.

## Physical stage and true bands

Only the old physical copies at \(c=0,1\) may have old
weights; the two distinct pilot rows at \(c=s=-46/63\)
are **both unweighted**. Their virtual combination \(L_s\)
evaluates \(D\) and integrates \(J_cD\) on every old input,
where \(J_c=\int_0^c\), but is not a literal clean stage.
The new block has ten physical rows, with the earliest
forward row \(\kappa\) at \(s\), and uses the ordinary
fold without a low correction
\[
 (Av)_L=E J_c D(v_O)+N Z(v),\qquad
 Z(v)=v_L-E D(v_O).
\]
Assume \(N\) lower triangular in the forward physical
order. The \(\kappa\)-row is necessarily
\(J_cD(v_O)(s)+d\,Z_\kappa(v)\) for a real \(d\).

Let \(Z_m\) be the actual span through size \(m\) and
\(W_m=Z_m^\perp\) on the new rows. For every \(d\),
\(e_\kappa\in W_8\setminus W_9\).
Indeed the two old pilot primitive outputs first differ
on a child of size four, as exactly replayed by the old
packet. Through root size eight there is at most one
unequal factor in the product at these two pilots,
so their signed mean is the product of the signed
primitive means. Inductively \(Z_\kappa=0\) on those
children; the literal \(\kappa\)-output is the same
product. On the actual size-nine square of two size-four
clock bushes the \(\kappa\)-output has no low correction
and \(Z_\kappa=-v_2\ne0\), the negative of the old
variance. This is not a claim that the stage is clean.

Write \(B_3=c(c-1)(c-s)\), \(B_2=c(c-1)\), and let \(P_j\)
denote the degree-at-most-\(j\) polynomials. At size eight
the shallow band \(E B_3P_4\) is exact as checked in the
original packet. Clock padding gives \(E B_3P_5\subset Z_9\).
The true square provides an additional sampled
polynomial of degree eight, divisible by \(B_2\) but
not \(B_3\). Its primitive input is size four with
\(Z=0\), so its late outputs are pure at **all** late
rows. Its old decoder value at \(s\) carries the nonzero
variance; the two endpoint copies are exact for this
square. Hence \(E B_2P_6\subset Z_9\), including any
loss of rank when evaluated at repeated sites.
The clock difference \(Z(cv)-cZ(v)\) lies in \(E B_3P_3\),
using the original old evaluation laws and degree six.
Thus \(E B_2P_7\subset Z_{10}\).
If the other nine late clocks are distinct and disjoint
from \(B_3\), their restrictions of the five grade-eight
polynomials are independent; projection to those slots
takes the true \(W_8\) to dimension at most four.
The optional \(\kappa\)-coordinate by itself is not a new
direction on those nine slots.

## Deformation of an actual completed order-fourteen fold

Now assume that this unaided physical fold already has
ordinary order at least fourteen with its stated old weight
support. Use \(X=1-c\) and \(M=N^\top\) in reverse order.
Let \(w=b_L\). Weighted grafting of actual trees and scalar
integration by parts give
\[
 M(w X^j)-wX^{j+1}/(j+1)\in W_{13-j}\quad(0\le j\le6);
 \qquad MW_m,\ XW_m\subset W_{m-1}\quad(m\ge8).
\]
The pure integral terms have degree at most \(6+j\).
For closure the differences \(Z(Av)-NZ(v)\) and
\(Z(Xv)-X Z(v)\) are sampled degree-at-most-six polynomials
vanishing at all three old copy labels, hence in \(E B_3P_3\).
Both computations use the true original profiles.

The map \(p\mapsto w p(X)\) is injective on \(P_5\),
and \(wP_5\cap W_{10}=\{0\}\).
Test any claimed intersection with the actual band
\(E X(1-X)p\subset Z_{10}\).
The old weights lie at its zero endpoints and scalar
quadrature is exact at degree at most twelve. The pairing
would equal \(\int_0^1 X(1-X)p^2\), strictly positive for
\(p\ne0\).
Therefore there exists a real covector \(\ell\) on the ten
raw new coordinates killing \(wP_4+W_{10}\) and satisfying
\(\ell(wX^5)=1\).

Put \(M'=M+\epsilon e_\kappa\ell\) for any real \(\epsilon\).
This changes only the earliest forward column of \(N\);
the new \(N'\) is still causal. The row sums are unchanged
because \(Z(1)=0\).
The fifth weighted scalar adjoint defect changes by
\(\epsilon e_\kappa\) and the first five, with exponents
zero through four, remain unchanged. The fifth defect
statement does not substitute for ordinary order.

To prove actual ordinary order, let \(k=\ell^\top\).
Every word of length at most four in \(X,M\) applied to
\(w\) lies in \(wP_4+W_{10}\): inductively a word of length
\(j\) gives \(w p\) of degree at most \(j\) plus \(W_{14-j}\)
by the displayed actual adjoint relations.
Thus all such words pair to zero with \(k\).
The words of length at most five agree for \(M\) and \(M'\),
by induction: the rank-one update kills each earlier word
of length at most four. This same word annihilator is
available for successive rank-one updates. It is not
necessary to assume that the whole \(W_{10}\) is unchanged.

For any true rooted tree through size fourteen, a new
primitive-source term requires \(Z'_\kappa(v_\chi)\ne0\),
so its child \(\chi\) has size at least nine. A change is
therefore first possible at size ten. At any affected root
there is only one child \(\chi\) with either a source
change or an already changed stage vector: two children
of size at least nine would already require size nineteen.
All siblings together have total size \(d\le4\), and
their late primitive outputs are exactly scalar monomials
in both tableaux by the common through-six decoder.
The change of this root on the late rows is consequently
\[
 \gamma c^d\bigl(N\Delta_\chi
              +\epsilon k\, Z'_\kappa(v_\chi)\bigr),
\]
with the actual scalar \(\gamma\) for those siblings.
No old stage changes. Keeping the modified residual
in the source scalar already incorporates iterative
interactions with the perturbation. Each propagated
\(N\) counts one rooted step; a non-ladder sibling
collection costs its **total size \(d\)** in clock steps,
not just its number of children. Expanding recursively
therefore gives only words in \(N,X\) on \(k\) of length
at most \(14-10=4\) (since \(c=1-X\)).
Their transposes kill \(w\). All physical weighted order
conditions through fourteen remain satisfied.

This establishes an actual conditional deformation with
unaltered through-nine stage profiles, unchanged old
geometry and scalar quadrature, and a freely moved fifth
adjoint defect in the true \(W_8\setminus W_9\) direction.
It does not repair the distinct issue of nonzero physical
weights on the original two pilots.
