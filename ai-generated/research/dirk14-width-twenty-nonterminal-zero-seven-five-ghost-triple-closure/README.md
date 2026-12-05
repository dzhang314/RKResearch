# The five-ghost, no-clean seven-zero-pool triple is impossible

**Scoped theorem.** Take the real ordinary lower triangular order-fourteen width-20 nonterminal rank tuple of the [seven-zero-pool reduction](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md): \(b_s\ne0,c_s\ne1,e_6=13,e_7=15,e_{11}=19\), seven numerical \(d=D_2\)-support labels with every pool zero, \(C(2)\) failing, exactly five literal joint-zero ghost rows and no weighted clean row.

There is no such tableau. This exhausts the fifteen-dirty case with six pairs and one triple. The distinct five-ghost one-clean case, the four-clean case, and other rank/support allocations remain open by this proof.

## 1. The single triple supplies exactly one local seventh direction

Use the actual local \(d\)-covector space \(W\) and its label map \(\tau\) from the seven-pool proof. The true literal joint ghost space \(K\) has dimension five, \(f_4=3,f_5=4\), \(F_5\subset K\), and \(f_6=6,f_7=8\). There are fifteen actual dirty rows: six two-coordinate labels and exactly one three-coordinate label, denoted by \(\sigma\).

All ordinary weights outside the seven dirty labels are zero, since there is no weighted clean. The seven numerical pools of ordinary weights must all be nonzero by the positive degree-twelve square test. Their monic hull is orthogonal to degree six using the ordinary moments through degree thirteen. Thus the seven labels are precisely the seven nonzero Gauss roots of \(L_7\).

Every actual \(b\odot f\) for \(f\in F_7\) is in \(M_7=\operatorname{Ann}E_6\) and is supported on the fifteen dirties, since \(b\) is zero on the five ghosts. Its numerical pools on the seven dirty labels vanish by the degree-six scalar annihilation and Vandermonde. In particular, if additionally \(f\in W^\perp\), then its two entries on each dirty pair are equal (the pair's two \(d\)-values are nonzero and opposite). The pooled \(b\)-condition and the nonzero ordinary pair mass then force both values zero. On the actual triple the vector restricts to the kernel of the two covectors \(d|_\sigma,b|_\sigma\), which are independent because their sums are zero and nonzero, respectively. This local kernel has dimension one. Write \(u\) for a nonzero representative in that triple, zero everywhere else.

Hence \(F_7\cap W^\perp\subset K+\mathbb R u\). The actual \(M_6=d\mathcal P_4\subset W\) gives \(\dim\tau(E_7)=15-13=2\), since \(W^\perp\) lies in \(E_7\). The scalar evaluations in \(E_7\) have zero \(\tau\), so \(\tau(F_7)\) also has rank two and its kernel has dimension six. Therefore

\[
           F_7\cap W^\perp=K+\mathbb R u .
\]

The seven-pool rank reduction has already paid \(L=F_6\cap W^\perp\) of rank five and one-dimensional \(\tau(F_6)\), all seven entries of the latter's generator nonzero. Choose \(H\in F_6\) with that nonzero \(\tau\)-vector. Then \(H,CH\) have independent \(\tau\)-images, and the genuine spaces are

\[
               F_6=L+\mathbb R H,\qquad
               F_7=K+\mathbb R u+H\mathcal P_1(C) .
\tag{1}
\]

In particular on actual dirty rows at labels **other than** the triple, the true \(F_6\) trace is a line and the \(F_7\) trace is \(H\) times affine polynomials. We do not assume anything about the individual \(u\)-values on the three-row block, or their visibility through \(F_6\).

## 2. If the five literal ghosts were all genuine grade six

Suppose \(K\subset F_6\). Since \(K\subset W^\perp\), equality \(K=L\) then holds. Choose the first three distinct exterior numerical labels \(a,b,c\) **other than** \(\sigma\) in actual chronology. They are distinct nonzero Gauss roots, and let \(V_3(X)=(X-a)(X-b)(X-c)\). Use all scalar inputs

\[
                  p=(X-\sigma)V_3 P,\qquad \deg P\le2 .
\]

They have degree at most six. Subtract their values on the five literal ghosts as a true \(K\subset F_6\) vector; the resulting grade-six input is zero throughout the prefix through the third selected debut. This includes all actual earlier triple peers, repeated or interspersed, because the input includes the factor \(X-\sigma\). Its primitive outputs \(Jp(a),Jp(b),Jp(c)\) (where \(Jp(y)=\int_0^y p(x)\,dx\)) therefore lie in the genuine two-dimensional affine head trace of (1) at these three nontriple rows.

But the primitive evaluation map on \(V_3\mathcal P_3\) has one-dimensional kernel spanned by \(p_0=(XV_3^2)'\), by the three distinct double roots and primitive root at zero in degree at most seven. The additional required root at \(\sigma\) excludes that kernel: \(V_3(\sigma)\ne0\) and
\[
        V_3(\sigma)+2\sigma V_3'(\sigma)\ne0
\]
for every four-distinct-Gauss role. This last fixed fact is checked independently below: the symmetric product over all \(\binom73\cdot4=140\) roles has nonzero reductions 183 and 824 at split primes 1321 and 1657.

Hence the primitive evaluation map is injective on the three-dimensional displayed input space, in contradiction with the actual trace rank at most two. So \(K\not\subset F_6\).

## 3. The true fifth ghost hyperplane is clock-local

Since \(L=F_6\cap W^\perp\) has rank five and \(K\subset W^\perp\) has rank five, its intersection with \(K\) contains \(F_5\) of rank four; the preceding exclusion makes that intersection exactly \(F_5\). In particular
\[
                  F_6\cap K=F_5 .
\]
As \(K\) is clock-invariant, the genuine inclusion \(CF_5\subset F_6\) now gives \(CF_5\subset F_5\). Thus the actual fifth space is an invariant hyperplane inside the literal \(K\). Its nonzero annihilating covector on \(K\) is a clock eigenvector, so is supported at one numerical ghost label \(\zeta\). For any scalar polynomial divisible by \(X-\zeta\), its values on all five literal ghosts form a genuine vector in \(F_5\). This conclusion does not require that the covector's numerical pool be nonzero or that \(\zeta\) differ from any exterior label.

## 4. Two scalar ranks at fixed nontriple labels contradict that hyperplane

Use the first two distinct nontriple exterior labels \(a,b\) in the original chronology, then the third \(c\), as before. Define
\[
          R=(X-\zeta)(X-\sigma),\qquad
          V_2=(X-a)(X-b),\quad V_3=V_2(X-c).
\]
The scalar inputs \(V_2R,XV_2R\) have degree at most five. Subtract their values on the five ghosts as genuine \(F_5\) vectors by §3; the resulting grade-five inputs vanish on the entire causal prefix through the second selected debut, including every possible earlier triple peer by the factor \(X-\sigma\). Their numerical outputs are zero, and their pure primitive discrepancies on the two chosen nontriple rows must be in the true exterior sixth line of (1). Therefore
\[
             D_2(\zeta)=
             \det[\,J(V_2R)(z),J(XV_2R)(z)\,]_{z=a,b}=0.
\tag{2}
\]

At the first three selected labels \(a,b,c\), put \(U(z)=J(V_3R)(z)\), \(S(z)=J(XV_3R)(z)\). The former input is grade five after its actual ghost mask clearance and zero throughout its prefix, so \(U(z)\) is a scalar multiple of the actual sixth head on those rows. This primitive evaluation vector is nonzero: its primitive has degree at most six and cannot have double roots at \(a,b,c\) and zero at zero. The scalar multiple relating it to the head is thus nonzero. The latter input costs grade six after the same mask clearance; its true primitive discrepancy is the affine seventh trace of (1). Hence
\[
             D_3(\zeta)=
             \det[\,U(z),z U(z),S(z)\,]_{z=a,b,c}=0 .
\tag{3}
\]

Equations (2) and (3) are necessary polynomials in \(\zeta\) of degrees at most two and three, respectively. They are derived from genuine physical inputs with the triple killed by an actual scalar factor, never by a fictitious elimination of its rows. A common root requires the padded degree-\((2,3)\) Sylvester determinant of these polynomials to be zero, even if leading coefficients drop.

The product of the squares of these padded determinants over the \(7\binom62\cdot4=420\) fixed roles (triple label, unordered first two nontriple labels, distinct third) is symmetric in the seven fixed Gauss roots. Its rational value is prime-integral at split primes 1321 and 1657: the leading coefficient of \(L_7\) and the finitely many integration denominators up to seven are units there. Its exact reductions are **30 and 1002**, both nonzero. The replay explicitly uses the fixed padded Sylvester matrices, including any degree drops at the second prime; it does not use a resultant after silently lowering the degree. Squaring removes orientation signs. Consequently none of the true algebraic determinants is zero, precluding a common root over the reals or an algebraic extension for every role.

Thus (2) and (3) cannot hold simultaneously. This contradiction excludes the other possibility in §3 and therefore the entire original five-ghost no-clean triple branch.

## Replay

The finite norms above are independently checked by polynomial determinant products versus evaluation/interpolation and modular matrix elimination in two modes. Only the fixed Gauss roots and rational denominators are reduced modulo the split primes; no unknown real tableau coefficient is specialized. The actual pure and causal mask argument remains mathematical, not a native Lean claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
