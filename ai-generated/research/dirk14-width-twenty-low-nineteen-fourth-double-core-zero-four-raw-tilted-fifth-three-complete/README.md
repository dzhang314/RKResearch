# Four physical raws on a zero-core line violate the original omitted slope

**Scoped theorem.** No real ordinary lower triangular twenty-stage
Runge–Kutta method has order fourteen and actual ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
              =(12,14,15,16,18,19,20),\qquad f_5=3,
\]
with maximal clock-invariant \(\dim U=3\) in \(M_4\)
and a one-dimensional reflected-zero component \(U_0\)
supported on exactly four physical raws. Grade is rooted
size minus one, \(K=M_3\), and \(M_j=\operatorname{Ann}E_{13-j}\).
There is no \(U_0\subset K\) premise and no choice of pivot
weight, peer chronology or literal terminal clock.
Two-raw lines, higher-dimensional origin components and other
rank tuples are not concluded by this proof.

## 1. Localize the genuine sixth variation on the whole clock-one fibre

Let \(u\) generate \(U_0\), let \(I=\operatorname{supp}u\)
on the forward clock \(C=1\), and use the physical pairings in
forward indices until the final reflected read. The
[support census](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-tilted-support-census/README.md)
gives the exact one-clock traces
\[
 E_6|_I=E_7|_I=E_8|_I=E_9|_I,\quad
 \dim E_6|_I=3,\quad \dim E_4|_I=\dim E_5|_I=2 .
\]
The original \(E_3|_I\) is constant, and \(F_3=\mathbb Rg\)
is invariant with \(g\ne0\). Thus \(Cg=\rho g\) for a
real clock \(\rho\), so its entire support is at \(\rho\).
Choose \(f\in F_4\) with nonconstant trace on \(I\); this
exists since all scalar powers and \(F_3\) are constant there.
The exact forward flags in the census give
\[
 \begin{split}
 F_4&=\mathbb Rg+\mathbb R f,\qquad F_5=\mathbb Rg+f\mathcal P_1(C),\\
 S_5:=F_5+CF_5&=\mathbb Rg+f\mathcal P_2(C),\\
 F_6&=S_5+\mathbb Rw,\qquad F_7=F_6+CF_6 .
 \end{split}
\]
Polynomial multiplication on a profile means coordinate
multiplication by the corresponding scalar clock polynomial.
The true \(S_5+CS_5=\mathbb Rg+f\mathcal P_3(C)\) has rank five.
Indeed it has rank at most five, and rank four would make
the rank-four \(S_5\subset F_6\) invariant, contrary to the
[true forward three-detector cap](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags).

The old \(w|_I\) is independent of the \(1,f\) trace
directions by the earned sixth increment. Choose a physical
linear read supported on \(I\) annihilating \(1_I,f|_I\)
and nonzero on \(w|_I\). Its kernel in the true rank-six
\(F_7\) must be exactly the above rank-five \(S_5+CS_5\).
It kills \((C-I)w\) since all clocks of \(I\) equal one.
Thus as an equality of original arrays
\[
                        (C-I)w=\gamma g+fR(C),\qquad \deg R\le3 .
\tag{1}
\]
On \(I\) the left side is zero and \(g|_I\) is constant.
Since \(f|_I\) is nonconstant, \(R(1)=0\).
Write \(R(x)=(x-1)R_2(x)\) with \(\deg R_2\le2\).
If \(\rho\ne1\), set
\[
                    w_* = w-fR_2(C)-\frac{\gamma}{\rho-1}g .
\]
If \(\rho=1\), restrict (1) to the **entire** physical clock-one
fibre, not just \(I\): the left side and \(fR(C)\) vanish
there, and all nonzero entries of \(g\) lie there, so
\(\gamma=0\). In this case set \(w_*=w-fR_2(C)\).
In either case \(w_*\in F_6\), \((C-I)w_*=0\) on the
whole original array, and its restriction to \(I\) still
supplies the third trace direction because only the
\(1,f\) trace was subtracted. The newly localized direction
may have clock-one entries outside \(I\); none are discarded.

## 2. The genuine grade-ten product detects the origin line

The exact signed moments \(u^{\mathsf T}1=u^{\mathsf T}f
=u^{\mathsf T}f^{\odot2}=0\) hold in grades \(0,4,8\)
since \(u\in M_4=\operatorname{Ann}E_9\). All four physical
entries \(u_i,\ i\in I\), are nonzero. The census leaves the
following two alternatives for the nonconstant \(f|_I\).

* **Two classes of size two.** The two \(u\)-sums vanish
  separately. Since \(w_*|_I\) is not constant across both
  classes, at least one two-raw class has unequal values of
  \(w_*\); its signed \(u_i w_{*,i}\)-sum is then nonzero
  as its two nonzero \(u_i\)'s are opposite. The total
  signed \(w_*\)-sum is zero because \(w_*\in E_6\).
  Hence the two class sums are opposite and nonzero.
  Multiplying the sums by their two distinct \(f\) values
  gives \(u^{\mathsf T}(f\odot w_*)\ne0\).
* **Four distinct values.** The actual \(f^{\odot2}\in E_8\)
  restricts to the true \(E_6|_I=E_8|_I\).
  The distinct values make \(1_I,f|_I,f^{\odot2}|_I\)
  independent, so they span this exact rank-three trace.
  The \(f^{\odot2}\) coefficient in \(w_*|_I\) is nonzero.
  The already vanished three signed moments and the
  nonsingular four-point Vandermonde imply
  \(u^{\mathsf T} f^{\odot3}\ne0\). Here the cube is a
  numerical trace test, not a claimed grade-nine profile.
  Consequently \(u^{\mathsf T}(f\odot w_*)\ne0\) here too.

Thus \(z=f\odot w_*\) is a true \(E_{10}\) vector by
grade \(4+6\), supported on the complete physical clock-one
fibre, with \(u^{\mathsf T}z\ne0\).
By the
[actual reverse bands, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands),
\(K\subset U\) and \(\dim K=2\).
Each \(q\in K=\operatorname{Ann}E_{10}\) pairs trivially
with \(z\). Its physical component in \(U_0\) is a
multiple of \(u\); every proper reflected clock component
of \(U\) has disjoint support from \(z\).
It follows that each such multiple is zero, hence
\[
       K=U_{\mathrm{proper}},
       \qquad U_{\mathrm{proper}}
           =\text{the sum of all nonzero reflected clock components of }U .
\tag{2}
\]
Equality uses the exact proper-core dimension two, not a
prior assumption of invariance of \(K\).

## 3. The actual anchored omission cannot have its earned slope

Return to the original reflected clock \(Y\), weights \(v\)
and causal omission \(Q=I-E\pi\) into \(U\).
Let \(a,b\) be the first two actual proper retained scalar
labels, and \(P_0(x)=x(x-a)(x-b)\). The
[original buried-weight theorem, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#2-two-actual-scalar-determinations-and-the-narrow-fourth-debut-budget)
earns
\[
                         L(Q(vP_0(Y)))\ne0
\]
for these true ranks and \(\dim U=3\), where \(L\) is the
affine slope of the original omitted \(N\)-advance modulo
\(U\), with \(L(K)=0\). That argument uses anchored
strict histories even with retained zeros. It has no
proper-only core, containment, pivot-weight or terminal
assumption and applies to this actual original tableau.
But \(Q\) commutes with clock multiplication and \(P_0(0)=0\),
so \(Q(vP_0(Y))=P_0(Y)Qv\) has zero \(U_0\) component.
It therefore belongs to the genuine \(U_{\mathrm{proper}}=K\)
of (2), where the slope vanishes. This is the desired
contradiction. No mark at any peer, numerical screen,
tableau transformation or unrestricted stage bound is
used.
