# The three proper exterior cleans exclude an active live-pool triple

**Theorem.** Let a real ordinary lower triangular twenty-stage Runge–Kutta
tableau have order fourteen, with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=0,\quad f_5=3.
\]
Use the strict cyclic support \(R=\operatorname{supp}\xi\), hidden cubic
\(g|_R=0\), and a true \(M_2\) generator \(q=\xi m(C)\) with an actual
affine zero at a clock \(\rho\) in \(R\). Suppose the active pole block
has three physical raws with nonzero signed pool \(\sum_{i\in R:c_i=\rho}\xi_i\).
Then the allocation with three ordinarily weighted exterior cleans all
at nonzero clocks is impossible. There is no ordering assumption on
the three pole raws relative to the three cleans, and \(\rho=0\) is allowed
in the argument. The two-clean and weighted-origin live triples are
not covered.

Grade is rooted size minus one. \(E_j\) and \(F_j\) are the original
stage bank and its pure-error subspace through grade \(j\);
\(M_j=\operatorname{Ann}E_{13-j}\). Write
\(J f(X)=\int_0^X f(x)\,dx\). All reads below are in the
original tableau.

## 1. True bands and the nominal profile

The [active-pole census, §§1–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md)
pays sixteen physical raws in \(R\), thirteen off-pole singletons, one
weighted pole raw with nonzero contrast coefficient, and a pole clock
distinct from all clean clocks. Put \(I=\{i\in R:c_i=\rho\}\).
There is one nonfirst unweighted exterior raw \(s\), with
\(K_0=\mathbb R e_s\); it and the three cleans exhaust the exterior.
The [common hidden-cubic ingress, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds)
gives \(0\ne g\in K_0\cap F_3\), so the actual axis \(e_s\) belongs to
\(F_3\). The census also pays \(v\in F_4\), a nonzero real
polynomial \(P_4\) of degree at most four with \(v_i=P_4(c_i)\)
on \(R\setminus I\), and
\[
 Z=K_0+\mathbb R z_\rho,\qquad
 F_6=Z+v\mathcal P_2(C),\qquad F_7=Z+v\mathcal P_3(C).
\tag{1}
\]
Here \(z_\rho\) is supported on the actual unweighted pole raws.
No constancy of the three \(v_i\)'s on \(I\) is assumed.

Let \(a,u,t\) be the three distinct nonzero clean clocks in actual
physical order, and write \(i_a\) for the row with clock \(a\).
Their axes lie in \(E_7\) since \(M_6=\xi\mathcal P_5(C)\) is
supported on \(R\). For any such exterior axis \(e_i\),
\(b^\mathsf T(e_i\odot f)=0\) for \(f\in F_6\) by the original
grade budget \(7+6=13\); the exterior clean has \(b_i\ne0\).
This gives literal \(F_6\) vanishing at each actual clean, hence
\(F_5\) vanishing, and (1) gives \(F_7\) vanishing from \(v,Z\subset
F_6\). Thus the needed grade-seven read does not pair two grade-seven
vectors.

By the common ingress, the original \(C(2)\) condition is
\(Ac=c^{\odot2}/2\). Lower triangularity gives \(c_1=A_{11}\)
and \(A_{11}c_1=c_1^2/2\), hence \(c_1=A_{11}=0\) over the reals.
Every positive-grade rooted stage column then vanishes at row
one: each has a nonempty product of \(A\)-reads and the entire
first row of \(A\) is zero. Its exact scalar monomial also vanishes;
grade zero has zero pure discrepancy. Thus \(v_1=0\).
The first raw cannot be \(s\), whose axis is nonzero in \(F_3\),
nor any of the three proper cleans. It is in \(R\).
If \(\rho\ne0\), it is off the pole and gives \(P_4(0)=0\).
If \(\rho=0\), it belongs to \(I\) and no conclusion \(P_4(0)=0\)
is drawn.

The census, §§3 and 5, excludes the all-Gauss allocation and the
all-proper \(\Lambda=0\) allocation. The latter gate uses
\((X-\rho)(X-a)(P_4(c)-v)\) with the true \(s\) axis
cleared, so the entire pole is killed even at \(\rho=0\).
For completeness the non-Gauss contrast (4) of the census has
support at the four distinct actual labels \(a,u,t,\rho\).
Writing \(B_4=(X-a)(X-u)(X-t)(X-\rho)\), its test budget
is degree nine; consequently \(B_4P_4\) is orthogonal to
\(\mathcal P_5\) and belongs to
\(\operatorname{span}(L_6,L_7,XL_7)\).
At each non-Gauss clean \(d\) we have \(L_7(d)\ne0\) and
\(L_6(d)/L_7(d)=\Lambda d-1\). Any two distinct such
zeros force the constant and linear coefficients in the
remaining \(L_7\) multiple, yielding
\[
 B_4P_4 \ \propto\ X W_\Lambda,\qquad
 W_\Lambda=H-\Lambda L_7,\qquad H=(L_6+L_7)/X .
\tag{2}
\]
Here \(\propto\) denotes a nonzero scalar, since \(B_4P_4\ne0\).
At \(\Lambda=0\) the just-described mask would give the previously
excluded \(J[XH/((X-u)(X-t))](a)=0\) on the three distinct proper
roots \(a,u,t\) of \(H\). We henceforth have \(\Lambda\ne0\).

Equation (2) makes \(\deg P_4=4\). Rescale \(P_4,v\) by the
same nonzero constant to make \(P=P_4\) monic, keeping the bands (1).
The polynomial \(W_\Lambda\) has degree seven and is orthogonal
to \(\mathcal P_5\) for the positive weight \(X\) on \((0,1)\):
\(XW_\Lambda=L_6+L_7-\Lambda X L_7\).
It has at least six distinct interior sign-changing roots,
since multiplying by the product of fewer sign-changing
factors would contradict the orthogonality. Six odd-multiplicity
roots in degree seven leave no room for a repeated root, either
among those six or elsewhere. In particular \(a\ne0\) and its
root in \(XW_\Lambda\) is simple. As \(B_4\) already contains
\(X-a\), (2) implies \(P(a)\ne0\).

If \(\rho\ne0\), the literal first-row argument gives
\(P=XQ_3\) with \(Q_3\) monic cubic; set
\(P^\dagger=(X-\rho)Q_3\).
If \(\rho=0\), the factor \(X\) instead comes from \(X-\rho\)
in \(B_4\); set \(P^\dagger=P\). In either case
\[
 (X-\rho)P=XP^\dagger,\qquad
 \frac{W_\Lambda}{X-a}\ \propto\ (X-u)(X-t)P^\dagger ,
\tag{3}
\]
and \(P^\dagger\) is monic quartic. This allows a numerical zero
root of \(W_\Lambda\) where consistent; it assumes no
multiplicity of \(P\) at zero beyond the forced factor when
\(\rho\ne0\).

## 2. Original commutator and primitive reads

Define the true grade-at-most-four input
\[
 M=P(c)-v-\bigl(P(c_s)-v_s\bigr)e_s .
\]
Its model is \(P\). The grades of \(CM,C^2M\) are at most
five and six and their models are \(XP,X^2P\), respectively.
On the physical prefix through \(i_a\), the input \(M\)
is supported on the actual earlier pole raws and \(i_a\):
it is zero on \(s\), off-pole \(R\) raws, and the other
two cleans are physically later. At \(i_a\) it has value
\(P(a)\), and \(C\) scales the entries on the pole by \(\rho\).
In particular if \(\rho=0\), the actual row one belongs to
this very pole block and contributes no separate term.
The entries on that block need not agree or be nonzero.

Let \(K=CA-AC-A^2\). The scalar identity
\(XJf-J(Xf)-J^2f=0\) gives \(KM\in F_6\) and
\(K(CM)\in F_7\), because \(K\) advances grade by at most
two. Both vanish at \(i_a\) by the paid bands. Set
\(L=\sum_{i\in I,\ i<i_a}K_{i_a i}M_i\), allowing
an empty sum. Lower triangularity gives the exact two reads
\[
  L+P(a)K_{i_a i_a}=0,\qquad
  \rho L+aP(a)K_{i_a i_a}=0 .
\]
Subtracting \(\rho\) times the first gives
\((a-\rho)P(a)K_{i_a i_a}=0\).
The two nonzero factors are distinct pole/clean labels and
the simple-root guard just proved. Thus
\(K_{i_a i_a}=-A_{i_a i_a}^{\,2}=0\) and the original
clean is explicit. No signed or ordinary pole weight
or individual earlier tap was divided out.

Let \(S=\sum_{i\in I,\ i<i_a}A_{i_a i}M_i\).
The actual advances \(A C^m M\) for \(m=0,1,2\)
have errors in \(F_{5+m}\), all zero at \(i_a\).
There is now no diagonal contribution; hence
\[
 J(X^m P)(a)=\rho^m S\quad(m=0,1,2).
\]
For \(m=0\) the right side is \(S\), also when \(\rho=0\).
Subtract successive \(\rho\)-multiples and use (3) to get
\[
                    J(XP^\dagger)(a)=J(X^2P^\dagger)(a)=0 .
\tag{4}
\]

## 3. The exact indexed-pair norm

At the actual clean \(a\), \(H(a)=\Lambda L_7(a)\ne0\)
because the cleans are non-Gauss and \(\Lambda\ne0\).
The [forward norm design, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-two-mask-norm-design/README.md#2-the-symmetric-products)
uses the monic sextic proportional to \(W_\Lambda/(X-a)\)
at its parameter \(Z=a\). All fifteen unordered indexed
pairs of its six roots are represented. By (3) the actual
pair \(\{u,t\}\) is one of them and its complementary
monic quartic is \(P^\dagger\).
For each complementary quartic \(\pi\) the two factors are
\(J(X^m\pi)(a)/a^{m+1}\), \(m=1,2\), and the respective
products are multiplied by \(H(a)^{10}\).
Here \(a\ne0,H(a)\ne0\), so (4) is a common zero of the two
actual rational norm polynomials. Their definitions and
this specialization require no original chronology or
ordinary weight from the zero-pool-double setting that
motivated the norm.

The [exact coprimality consequence](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-nonzero-last-proper-complete/README.md)
uses the fully reconstructed degree-120 reductions at 131,
their unit leaders and the multiplied-back gcd-one
certificate. Since both degrees are retained, the rational
Sylvester resultant has nonzero reduction, so these two
norms cannot have a common real zero. This is an application
of that numerical polynomial theorem, not a reduction of
the actual tableau or an import of its original physical scope.

**Verification and limits.** Check the local hashes and the
five parent manifests and their payloads, including the exact
p131 replay receipts pinned separately. No numerical replay
or repo modification is needed for this proof. The result
does not cover live triples with a weighted literal exterior
origin or with a literal exterior ghost, or change the
unrestricted real DIRK14 stage-count interval.
