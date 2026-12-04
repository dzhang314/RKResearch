# Real width-20 DIRK14: the tight nonterminal quadratic adjoint has at least thirteen nonzero pools

**Scoped result.** Start with an original real ordinary lower triangular 20-stage order-14 Runge–Kutta tableau, of true grade-six rank \(e_6=14\), whose last weight is nonzero and whose last abscissa is not one. Then its original second reflected adjoint defect has **at least thirteen distinct abscissae with nonzero pooled defect**. This excludes the zero-pool part of this one rank/terminal case. It does not exclude all tight tableaux or make a claim about lower \(e_6\).

Use grade \(j\) equal to tree order minus one, the actual ordinary and pure spaces \(E_j,F_j\), the actual diagonal clock \(C=\operatorname{diag}(\mathbf c)\) and \(Y=I-C\). In forward physical coordinates put
\[
                 d\coloneqq A^{\mathsf T}(\mathbf b\odot (1-\mathbf c))
                         -\tfrac12\mathbf b\odot (1-\mathbf c)^{\odot 2}.
\]
Let \(\mathcal P_k\) be real polynomials of degree at most \(k\), acting coordinatewise at the indicated abscissae. The [original width-20 rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#4-what-survives-at-the-two-tight-reflected-edges) gives genuine \(D_1=0\), \(C(2)\) failing, \(f_4\ge3\), \((f_6,f_7)=(7,8)\), \(e_6,\ldots,e_{12}=14,15,16,17,18,19,20\), and the exact spaces
\[
       M_j\coloneqq\operatorname{Ann} E_{13-j}
                 =d\mathcal P_{j-2}(Y),\qquad 2\le j\le7 .
\]
The genuine \(d\) has at least six distinct support clocks. Since \(M_7\) kills \(E_6\) scalar profiles through grade six, \(d\) kills scalar powers of \(C\) through degree eleven. Unless the \(d\)-pool vanishes at every numerical clock, Vandermonde thus gives the claimed thirteen live pools. So the goal is to rule out that all-zero alternative.

## 1. A zero pool at every clock forces at least sixteen defect-active physical rows

Suppose all \(d\)-pools vanish. Then every actual whole-clock indicator belongs to \(E_6\), since it kills \(d\mathcal P_5(Y)\). In particular \(C\mathcal P_6(c)\subset E_6\). The actual unit pure gain gives \(F_7=F_6+CF_6\): a clock-invariant \(F_6\) would have at least three extra directions by the [paid outgoing Hermite cut](../../lower-bounds/paid-beta/DIRK-PAID-GRADE-SIX.md#weighted-gram-and-triangular-rank-inputs). For the largest invariant subspace \(U\subset F_6\) the same cut gives \(8-\dim U\ge3\). Write \(r\coloneqq7-\dim U\ge2\).

We use the one-exit clock band
\[
                          F_6=U\mathbin{\oplus}w\mathcal P_{r-1}(c).
\]
Here is why it holds. Compress the real symmetric \(C\) to the orthogonal complement of \(U\) in \(F_6\). Its one-dimensional outgoing direction defines one linear functional there. Its successive compressed iterates span the dual, since their common kernel would be another invariant subspace in \(F_6\) orthogonal to \(U\). Choose \(w\) killed by the first \(r-1\) of the iterates but not by the last. The first \(r\) clock powers agree with their compressed versions and are independent (pair them against the same iterates in reverse order). In particular \(C^r w\) exits \(F_6\).

The true grade-\((7,6)\) pairing ensures \(F_7\cap\mathcal P_6(c)=0\), and \(E_7=\mathcal P_6(c)\oplus F_7\) by rank. Therefore \(E_7=E_6+C E_6\). This also follows directly from \(C\mathcal P_6(c)\subset E_6\). At \(E_7,\ldots,E_{11}\) the annihilators \(d\mathcal P_k(Y)\), \(k=4,\ldots,0\), are not clock-invariant on at least six actual \(d\)-labels. Each true unit ordinary step is thus the next clock step. Starting from the band in \(F_6\), we obtain
\[
             E_j=\mathcal P_6(c)\mathbin{\oplus}U
                      \mathbin{\oplus} w\mathcal P_{r+j-7}(c),
                  \qquad 6\le j\le12.
\]
There is no hidden extra scalar direction: all whole-clock constants, including every new \(C\)-multiple of \(\mathcal P_6(c)\), already belong to \(E_6\).

At each active label \(x\) write \(\delta_x\coloneqq \sum_{c_i=x}d_iw_i\). This is nonzero at every active label: otherwise \(d\) restricted to that block would kill the scalar constants there, all of \(U\) there (localization preserves \(U\)), and the sole head \(w\); it would kill the restriction of full \(E_{12}\), a contradiction. Since \(d\) kills \(E_{11}\), the \(\delta_x\) have zero moments through degree \(r+4\). Therefore there are at least \(r+6\ge8\) distinct active labels. Every such label has at least two physical \(d\)-active rows by its zero pool. The possible distinct active label counts are consequently \(8,9,10\).

## 2. Pure low grades use no actual defect-active coordinate

For \(k=4,5\) and \(f\in F_k\) the actual product and order tests give
\[
                        d\odot f\in d\mathcal P_k(Y),\qquad
                        \mathbf b\odot f\in d\mathcal P_{k-2}(Y).
\]
The first follows by testing \(d\) against \(F_kE_{11-k}\subset E_{11}\), and the second is the true \(F_kE_{13-k}\) zero pairing. Thus \(f\) agrees with a polynomial of degree at most \(k\) on all actual \(d\)-active rows, and vanishes wherever \(b_i\ne0,d_i=0\). Moreover \(\mathbf b\odot f\) pools to zero at every label. At any label whose total \(b\)-mass on the actual \(d\)-active rows is nonzero, the polynomial for \(f\) must vanish. Ordinary real scalar moments require at least seven distinct nonzero pooled \(b\)-masses: the square of the hull of at most six labels has degree at most twelve and strictly positive integral. At most one of these seven labels is lost per actual \(b\)-live, \(d\)-clean row. In particular, if at least \(k+1\) labels retain nonzero \(b\)-mass on their \(d\)-active rows, \(F_k\) is supported solely on rows with \(b_i=d_i=0\).

If there are nine or ten active \(d\)-labels, at most two physical rows remain outside them, so at least five labels retain their \(b\)-mass on active rows. The preceding test makes \(F_4\) supported on at most two physical coordinates, contradicting \(f_4\ge3\). Thus there are eight labels, \(r=2\), and \(\dim U=5\). The bands now read \(F_6=U\oplus w\mathcal P_1(c)\), \(F_7=U\oplus w\mathcal P_2(c)\). From \(C^2 F_4\subset F_6\) and \(C F_5\subset F_6\) we get \(F_4\subset U\) and \(F_5\subset U+\mathbb Rw\); the head powers are independent in the full band.

The actual \(\mathbf b\) vanishes pointwise on every vector in \(U\). Indeed for \(u\) localized at a numerical clock, \(\mathbf b\odot u\in M_6=d\mathcal P_4(Y)\). At least seven other distinct active \(d\)-clocks kill its multiplier, forcing the product to vanish. We next show that \(d\) also vanishes pointwise on \(F_4\). For \(f\in F_4\), its \(U\)-localization \(u_x\) at any active label \(x\) equals a constant \(P(x)\) on the \(d\)-active rows there, by the first identity above. Consequently
\[
                      d^{\mathsf T}(w\odot u_x)=P(x)\delta_x .
\]
This must be zero for each \(x\), by the following exhaustive grade placements.

* If \(F_5\) is not contained in \(U\), replace \(w\) by an actual \(F_5\) head, scaling and adding a member of \(U\) as needed. The local \(\delta_x\) remain nonzero since \(d\) kills each \(U\)-localization. Now \(w\odot u_x\in E_{11}\) by grades \(5+6\).
* If \(F_5\subset U\) and \(F_5\) is invariant, \(u_x\in F_5\); the product is again paid at \(6+5\).
* If \(F_5\subset U\) and \(F_5\) is not invariant, \(\dim F_5\ge4\) by \(\dim F_4\ge3\) and strictness, so \(U=F_5+CF_5\). Write \(u_x=v+Cv'\) with \(v,v'\in F_5\). Both \(w,Cw\) belong to \(F_6\), so \(w\odot v+(Cw)\odot v'\in E_{11}\).

Since \(\delta_x\ne0\), we have proved that \(F_4\) is supported on the literal coordinates with \(b_i=d_i=0\), of which there are therefore at least three. At least sixteen physical rows are \(d\)-active, so there is at most one \(b\)-live, \(d\)-clean row. In the preceding polynomial test for \(k=5\), at least six labels retain \(b\)-mass on their \(d\)-active rows. It follows that \(F_5\) is supported only on the joint-zero coordinates as well. As \(f_5\ge4\) and there are at most four such physical coordinates, \(F_5\) is exactly their full coordinate subspace, and \(f_4=3\).

## 3. The true fourth-to-fifth advance contradicts the coordinate mask

Write \(K=F_5\) for that literal four-axis coordinate subspace. The remaining physical rows carry all ordinary weights, so their actual clocks include at least two distinct nonzero labels. Let \(a,t\) be the first two distinct nonzero clocks in the unmasked chronology, including all remaining rows whether weighted or not. For
\[
                 p(X)=X(X-a)(X-t)q(X),\qquad \deg q\le1,
\]
take the vector \(u\in K\) that equals \(p(c)\) on the four masked actual coordinates. On the entire physical prefix through the second actual debut, \(u\) agrees with \(p(c)\); all its other clocks in the prefix are \(0,a,t\). At the two unmasked debuts, lower triangularity and the paid \(A p(c)-(Jp)(c)\in F_5=K\), \(Jp(x)=\int_0^x p(s)\,ds\), therefore give the two exact reads \(Jp(a),Jp(t)\) of \(Au\). The pair has rank two as \(q\) varies: simultaneous vanishing would give three distinct double roots \(0,a,t\) of \(Jp\) of degree at most five. But \(A F_4\subset F_5=K\), so the same two-coordinate map of \(A\) on \(K\) kills the three-dimensional \(F_4\), and has rank at most one. This contradiction proves the scoped result.

This argument uses the exact tight \(M_7\) flag and the real unit ordinary steps; it does not transfer either to the slack \(e_6<14\) cases or to the marked zero-quadratic edge. No signs on individual weights, distinctness of physical clocks, or nonzero diagonal hypotheses were used.

## Replay

The exact checks account for physical row/pool budgets and verify the symbolic two-debut determinant using independent rational computations. The causal and subspace proof is mathematical, not a new Lean-native width-20 result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
