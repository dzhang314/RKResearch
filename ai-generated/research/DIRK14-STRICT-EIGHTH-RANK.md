# A strict eighth-grade rank cut for terminal-one DIRK14

**Theorem.** In the normalized ordinary real width-20 triangular order-14 chart with \(C(2), b_{20}\ne0, c_{20}=1\), write \(t\) for the last support of \(w=(I-C)b\). Use the notation of [the terminal-one proof, §§1–3](DIRK14-TERMINAL-ONE-NULLITY.md) on the actual prefix \(P=1{:}t\), with \(L=(CA-AC-A^2)^P\), \(r_i=\dim E_i^P\), \(\nu_i=\dim(E_i^P\cap\ker L)\) and \(M_i=\operatorname{Ann}E_{13-i}^P\). Then
\[
                  r_8-r_6+\nu_6\ge7 .
\]
There is no hypothesis on total nullity. This is a written result using the earlier localized signed-cubic chronology, not a new Lean certificate or an unrestricted width-20 exclusion. At \(t=19\) it gives \(\nu_6\ge3\) when \(r_6=12\), and \(\nu_6\ge4\) when \(r_6=13\), because \(r_8\le16\).

The argument treats the possible seventh ranks together. The idea is to compare two kernel columns starting at different stages. The earlier stages already distinguish every pure column of grade six. Thus scalar identities among the two columns and their first advances become exact vector identities. A supported left row forces one of only two kinds of scalar identities; either contradicts the later first entry.

## 1. A scalar lemma

For \(Jg(x)=\int_0^x g(t)\,dt\), the descendants of an anchored polynomial \(g\) through three advances are obtained by applying up to three operations \(x,J\), where \(x\) denotes multiplication. Suppose
\[
  0\ne g\in x\mathcal P_4,\qquad W=(1-x)p,\quad 0\ne p\in\mathcal P_4,
  \qquad \int_0^1 W f=0
\]
for all these descendants \(f\). Then either:

1. \(g\) is a monomial of degree \(m\), with \(W\) killing \(x^m,\ldots,x^{m+3}\); or
2. up to scale \(W=(1-x)^s\) for an integer \(1\le s\le5\), and \(g\) has degree five and is orthogonal to \(\mathcal P_3\) under \(W\).

In particular **a single nonzero density cannot work for two independent inputs**. In the first case the moments are
\[
 M_n=\int_0^1 W x^n=\frac{P(n)}{(n+1)\cdots(n+6)},\qquad \deg P\le4.
\]
This follows by expanding \(p\) and integrating \((1-x)x^{n+i}\). The numerator is nonzero by testing \(p\) and has at most four roots, determining \(m\) uniquely. The second case has no zero moments and determines a line of inputs by positivity of \(x W\) on \((0,1)\).

**Proof.** Write \(g=\sum_{i=1}^5 g_i x^i\). At shift \(d\), the descendants \(x^d g,x^{d-j}J(x^{j-1}g)\) for \(1\le j\le d\) multiply the shifted coefficients by \(1,1/(i+j)\). Any \(d+1\) or fewer active exponents are separated, by clearing denominators and interpolating. With two nonzero terms use shifts one through three; with three terms use shifts two and three. They give at least five distinct monomials, or four in the consecutive case, where the next lower clock shift supplies a fifth. With four terms shift three gives four monomials. At shift two at most two terms are missing from this set (one at the start of each consecutive block); isolate them after subtracting the known terms. In every case five distinct zero moments are impossible.

With all five terms present put \(D_i=\prod_{j\ne i,\ 1\le j\le5}(i-j)\). The shift-\(d\) equations imply
\[
 g_i M_{i+d}=\frac{(i+1)\cdots(i+d)}{D_i}Q_d(i),
 \qquad \deg Q_d\le3-d,\quad 0\le d\le3 .
\]
Indeed, after division by the rising product the five coefficients annihilate all polynomials through degree \(d\). Lagrange interpolation gives the displayed nullspace by taking the top coefficient, and dimensions agree. Here \(Q_3\) is a nonzero constant by the four-root bound. Comparing shifts two and three gives
\[
 n M_{n-1}=(\alpha n+\beta)M_n\qquad(4\le n\le8).
\]
This extends to \(n=3\), then \(n=2\): the relations
\(Q_{d-1}(i)=(\alpha(i+d)+\beta)Q_d(i)\)
for \(d=2,1\) hold at \(i=2,3,4,5\) by the already established recurrence. Both sides have degree at most three, so they hold at \(i=1\) as well.

Integrate by parts. The polynomial \(-(1-\alpha x)W'+(\alpha-\beta)W\), of degree at most five, is orthogonal to \(x^2,\ldots,x^8\), hence zero. The positive vanishing order of \(W\) at 1 forces \(\alpha=1\); expansion in \(1-x\) leaves one power only. This proves the lemma.

## 2. What the localized cubic bound needs

A suffix supporting a nonzero anchored grade-five column with nonzero scalar model still admits **no plateau** of the projected \(M_3,\ldots,M_6\). Indeed, exactly as in [the localized cubic bound](DIRK14-TERMINAL-ONE-NULLITY.md#3-a-localized-reverse-cubic-bound), a plateau gives an invariant space containing \(w\) on the suffix. It then contains \(g(C)w\); pair with the supported column itself, in grade five, to obtain \(\int(1-x)g^2>0\). The multiplier is on the **row**, so one does not require grade ten in \(E_7\).

The same localized proof gives at least five dimensions of projected \(M_6\) in either of the following cases:

* The suffix supports two grade-five columns with independent anchored scalar models.
* It supports a grade-five column with the second scalar model of §1.

Here are the only changes to its hypotheses. The number of proper labels supporting \(b\), or detected modulo a clock-invariant \(U_4\) or \(U_5\), is at least five. If there were at most four, their hull \(p\) in the \(c\)-variable would give \(p(C)w\) zero or in that invariant space. It would annihilate all the supported descendants through three advances, of grade at most eight. The first case contradicts §1. In the second case §1 forces \(p\) to be a power of \(1-x\) up to scale. No positive-degree such hull can occur since proper labels exclude \(c=1\). An empty hull gives \(w\) zero or in the invariant space, already impossible by the supported test above.

In the monomial alternatives of the signed cubic chronology, \(Yd=\gamma Y^{j+1}b\in U_4\), \(\gamma\ne0,1\le j\le3\), annihilates the same descendants. Again §1 excludes two independent inputs. For one input it forces \((1-x)^{j+1}=W\). But \(U_4\) kills grade nine too, so also test the column multiplied by \((1-x)^4\). This would make \(g\) orthogonal to all of \(\mathcal P_4\) under \(W\), impossible by testing \(g/x\). The grade is \(9+j+1\le13\). All other parts of §3 use only the reverse flag and the proper-label count.

For clarity, uniqueness of the power for a given full-support \(g\) follows at shift three: \(g_i M_{i+3}\) is fixed up to scale by the displayed interpolation formula. The five moments \(M_4,\ldots,M_8\) determine \(p\) by positivity of \(x^4(1-x)\).

## 3. The fourth-grade kernel on every leading crop

First \(\dim M_6\ge5\), for any \(t\). In the [width-independent terminal-zero cubic proof](dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md#1-a-genuinely-saturated-terminal-zero-cubic-flag-is-impossible-at-any-size), take \(M_i\) padded by zeros after \(t\) in place of the terminal-zero flag there. All the required hypotheses hold. The corrected \(D_1,D_2\) vanish, all \(D_i\) for \(i\ge2\) are supported through \(t\) by triangularity, and \((D_3)_t=b_t(1-c_t)^3/6\ne0\): the equation \(D_2=0\)
at \(t\) first gives \(a_{tt}=(1-c_t)/2\). Keep all the original
physical rows through 20 in each reverse calculation; the
annihilators are padded by zero on \(t+1{:}20\). Both reverse
advances preserve this padding and advance the grade. The first reversed zero row and clock, the full scalar moments and annihilation of the constant are unchanged.

Put \(q=t-r_7-4\ge1\), so \(\dim M_6=q+4\). For the moment use the actual cropped ranks \(f_i^P=\dim F_i^P\). The output \(w\) evaluates profiles through grade twelve with density \(1-x\). The literal origin and the test of \(xS\) against \(S\), \(\deg S\le5\), separate seven scalar directions modulo \(F_7^P\). Pure growth is strict through seven: a plateau contains the cubic and would be invariant under \(A,C\), hence contain \(c\) by the cropped cubic argument, contrary to the positive weighted moment. Consequently
\[
 f_7^P\le r_7-7,\qquad f_6^P\le r_7-8=t-12-q\le7-q .
\]
The weighted degree-four rows and origin row of (1) give \(r_8-r_6+\nu_6\ge6\). Suppose equality. Then as in (1)
\[
 LE_6^P=F_8^P,\qquad \operatorname{Ann}F_8^P=M_5\oplus w\mathcal P_4(C)\oplus\mathbb R e_1.
\]

**Every nonempty leading crop has at most \(q\) grade-four kernel directions.** Otherwise choose a shortest such crop with more, then choose an anchored kernel column whose first nonzero position \(j\) is latest. Through \(j\) all those directions still restrict independently, and \(a_{jj}=0\). Lift the column to grade four on \(P\); the lift need only solve the kernel equations through \(j\).

The left kernel through \(j\) extends by zero, and all its rows kill \(F_8^P\). As in §2 of the original proof, the rooted square \(u^2-2A(g'(C)u)\) forces them to stop strictly before \(j\). If the lifted column is nonpure, the four-advance test and the localized cubic bound give at least \(q\) independent rows of \(M_5\subset M_6\) strictly before \(j\), and at least five dimensions on the suffix. This contradicts \(\dim M_6=q+4\). Neither argument uses the kernel equations after the first entry.

So the column is pure. Every grade-four column vanishing on \(Q=1{:}j-1\) must be pure too: otherwise add a multiple of the given column to get a nonpure first entry at \(j\), with the same cropped left kernel. Thus the restriction loses identical ranks on \(E_4^P,F_4^P\), giving \(\dim E_4^Q=5+\dim F_4^Q\). In particular the crop has at least five distinct clocks. Then \(\dim F_4^Q\ge2\), since otherwise its nonzero cubic line would be invariant under \(A,C\) and contain \(c^Q\) by the cropped cubic argument, allowing at most one nonzero clock. By shortest choice the kernel loss on \(E_4^Q\) is at most \(q\), so
\[
 7-q\le \dim L^Q E_4^Q\le \dim F_6^Q\le f_6^P-1\le6-q,
\]
where the pure column was lost. This proves the crop bound.

Now \(t-12-q\ge f_6^P\ge r_4-\nu_4\ge7-q\), using \(r_4=5+f_4^P\) and \(f_4^P\ge2\). Hence \(t=19\). Pure restriction then loses no rank since \(b_{20}\ne0\), so write \(f_i=f_i^P\) again. The [full grade-six ingress](dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives) gives \(f_6\ge5\), hence \(q=1\) or \(2\). Thus
\[
      f_4=2,\quad f_6=7-q,\quad f_7=8-q,\quad
      \nu_4=q,\qquad F_6^P=LE_4^P .
\]
Choose the latest first entry \(j\) among the grade-four kernel directions on \(P\), so the \(q\) directions restrict independently through \(j\). For \(q=1\) this is just the origin. For \(q=2\) the column is nonpure: otherwise \(\dim F_4^{1:j-1}\le1\), impossible by the low-clock argument in §2 of the original proof (using full \(E_{12}\)). Thus the crop through \(j\) has **total** nullity exactly \(q\): for \(q=2\) any extra left direction would again give two early \(M_5\)-rows in addition to five suffix dimensions.

If \(f_5=3\), then \(\nu_3\ge r_3-f_5=2\), so \(q=2\) and \(\nu_3=\nu_4=2\). This is exactly the earlier clock-algebra contradiction in §§4–5 of the original proof. Indeed the grade-three pivot gives the single earlier annihilator, which is clock-local and killed by \(N\); \(F_6^P=LE_4^P,F_8^P=LE_6^P\) and \(f_4=2,f_5=3,f_6=5\) are all the remaining rank inputs. Neither the total nullity nor \(\nu_5\) is used in that contradiction.

## 4. Two fifth-grade pivots and a faithful restriction

We have \(f_5\ge4\) and \(f_7\ge6+f_5-\nu_5\), hence \(\nu_5\ge q+2\). Since the crop through \(j\) has total nullity \(q\), choose two independent grade-five kernel columns vanishing through \(j\). Eliminate the earlier first entry from one so their first positions are \(j<k<l\); denote the columns by \(u,v\) and their scalar models by \(g,h\). Both diagonals vanish.

No pure grade-six column starts at any zero diagonal after \(j\). Indeed its preimage in \(E_4^P\) would solve the kernel equations strictly before that position. The crop bound shows that this restriction already comes from a global grade-four kernel direction, since all \(q\) restrict independently. Subtract that direction; the zero diagonal prevents a nonzero image at the next row. Thus \(g,h\) are independent: a pure combination would start at \(k\) or \(l\).

The left kernel through \(k\) has dimension at least \(q+1\) by the independent earlier directions and \(u\). Extend it by zero and apply (1). Its rows with zero polynomial part, modulo the origin, lie in \(M_5\) and end strictly before \(k\) by pairing with \(u\). There are at most \(q-1\) such independent rows modulo the origin by §2 above, since the suffix carries both models and \(\dim M_6=q+4\). Consequently, subtracting an origin multiple, there is a row through \(k\)
\[
             \lambda=p(C)w+\zeta,\qquad \zeta\in M_5,\quad 0\ne p\in\mathcal P_4.
\]
Thus \(W=(1-x)p\) annihilates all descendants of \(h\) through three advances because \(v\) starts later. For \(g\), its direct clock tests read
\[
 \int W x^j g=\lambda_k u_k c_k^j \quad(0\le j\le3),
 \qquad \int W x^{d-j}J(x^{j-1}g)=0\quad(1\le j\le d\le3).
\]
The second equality uses \(a_{kk}=0\).

Restriction to \(Q=1{:}k-1\) is injective on \(F_6^P\). Indeed any grade-four column vanishing there must also vanish at \(k\) because otherwise its restriction through \(k\) gives an additional grade-four kernel direction, contrary to the crop bound. A nonzero scalar model is impossible by §2 of the original terminal-one proof: its four advances realize \(x^a p\), making \(\int x^a(1-x)p^2=0\). Thus \(\dim E_4^Q=5+\dim F_4^Q\ge7\) by the same five-clock cubic test. Applying \(L^Q\) loses at most \(q\) directions, and \(f_6=7-q\), proving injectivity. Consequently **every scalar identity among \(g,h,xg,xh,Jg,Jh\) is a true vector identity**: its difference is pure of grade at most six and vanishes on \(Q\).

## 5. The monomial alternative

Scale \(h=x^m\). The moments \(M_n\) vanish exactly at \(m,\ldots,m+3\). If \(m\ge2\), the primitive tests on \(g\) at shift three are
\[
          \sum_{i=1}^5 \frac{g_i M_{i+3}}{i+j}=0,\qquad 1\le j\le3 .
\]
At most three coefficients have nonzero multipliers (indices \(i>m\) or \(i<m-3\)); the Cauchy matrix forces them all to vanish. At shift two, then one, the only possible remaining indices with nonzero multipliers are respectively \(m-3,m-2\) when positive. Thus \(g\) is supported on \(m-1,m\).

If \(m=1\), the shift-three Cauchy nullspace on indices \(2,3,4,5\) is a line. Unless all four coefficients vanish, they are all nonzero. The shift-two equations then require \((i+3)M_{i+2}/M_{i+3}\) to be affine on these four indices (the same interpolation argument as §1 with multipliers \(1/(i+j)\) only). But the moment formula gives \((i-2)(i+9)/(i+2)\), which is not affine there. Hence \(g\) would be proportional to \(h\), impossible.

For \(m\ge2\), subtracting a multiple of \(v\) and rescaling \(u\) gives \(g=x^{m-1}\). The scalar identities lift to \(Cu=v, Au=v/m\). Substitution in \(Lu=0\) gives \(Av=Cv/(m+1)\). At \(l\), \(Av\) vanishes, so \(c_l=0\), contradicting \(v_l=c_lu_l\ne0\).

## 6. The power-density alternative

Scale \(W=(1-x)^s\). The direct test on \(g\) has \(\lambda_k u_k\ne0\), since otherwise both \(g,h\) are orthogonal to \(\mathcal P_3\) under \(W\). The primitive test on \(Jg\) says \(\int(1-x)Wg=0\), so \(c_k=1\). The two models therefore span exactly the subspace of \(x\mathcal P_4\) orthogonal to \((1-x)W\mathcal P_2\), of dimension two by positivity.

The crop through \(l\) has at least \(q+2\) kernel directions from the earlier grade-four directions and both columns. Its left kernel yields **two independent densities** in \((1-x)\mathcal P_4\) by the same decomposition: modulo the origin, zero-density rows lie in \(M_5\) strictly before \(l\), of dimension at most \(q-1\) by §2 for \(h\). Both densities annihilate every primitive descendant \(x^{d-j}J(x^{j-1}h)\), \(1\le j\le d\le3\).

In \(\mathcal P_5\) the annihilator of these primitive descendants under integration has dimension at most two. Indeed they span at least five dimensions in \(x^2\mathcal P_6\): shift three gives three independent columns by Cauchy and shifts two and one supply earlier lowest powers. The pairing on \(x^2\mathcal P_6\) against \(\mathcal P_5\) has rank six by positivity, so the restriction loses at most one dimension. Two independent densities in the annihilator are \(W,W_0=(1-x)^{s-1}\): reversing integration for \(W_0\) gives \(W\) times a polynomial of degree at most two against \(h\). If \(s=1\), the two-dimensional realized density space would
contain \(1\), contrary to its divisibility by \(1-x\).
Otherwise \(W_0\) is itself realized by a supported left row. We have \(\int W_0 h\ne0\); otherwise \(W_0\mathcal P_4=\operatorname{span}(W_0,W\mathcal P_3)\) would annihilate \(h\). Since \(\int W_0 xh=\int W_0 h\), the direct readings at \(l\) give \(c_l=1\).

Finally \((1-x)g,(1-x)h,Jh\) lie in the three-dimensional subspace of \(x\mathcal P_5\) orthogonal to \(W\mathcal P_2\), by reversing integration. They are independent: \(Jh(1)\ne0\), for otherwise \(Jh=x^2(1-x)R\) with \(\deg R\le3\). Integration by parts in the four orthogonality equations for \(h\) shows that \(Jh\) is orthogonal to \(W_0\mathcal P_3\), since \(q\mapsto(1-x)q'-s q\) is invertible there on \(\mathcal P_3\); testing \(R\) contradicts positivity. The same subspace contains \(h\). The scalar identity therefore expresses \(v\) as a combination of \((I-C)u,(I-C)v,Av\). Each vanishes at \(l\), a contradiction.

This proves the claim.

## One unit of slack at the fourth-grade cut

In the same normalized chart let \(t=19\) be the last nonzero position
of \(w=(I-C)b\), and put \(\sigma=r_8-r_6+\nu_6-6\).
If \(r_7=14\), \(f_6=5\), and \(\sigma=1\), then every leading crop
\(Q\subseteq P\) has \(\dim(E_4^Q\cap\ker L^Q)\le2\).
In particular \(f_4=\nu_4=2\) and \(LE_4^P=F_6^P\).

The direct sum \(Z=M_5\oplus w\mathcal P_4(C)\oplus\mathbb R e_1\)
from [the terminal-one proof](DIRK14-TERMINAL-ONE-NULLITY.md#1-conventions-and-elementary-ranks)
still kills \(F_8^P\). Since \(LE_6^P\subset F_8^P\),
\[
 \operatorname{codim}_{\operatorname{Ann}(LE_6^P)}Z
   =(19-r_6+\nu_6)-(19-r_8+6)=1.
\]
This does not assume \(LE_6^P=F_8^P\).

Suppose a grade-four column \(u\) starts at \(i>1\) with
\(a_{ii}=0\) and nonzero scalar model \(g\). If the raw left
nullity through \(i\) is at least three, extend those left rows by
zero into \(\operatorname{Ann}(LE_6^P)\). At least two dimensions
survive the intersection with \(Z\). The
[rooted square and four-advance tests](DIRK14-TERMINAL-ONE-NULLITY.md#2-moving-rows-strictly-before-a-right-onset)
apply to the surviving rows: \(g(0)=0\), and the pure
\(u^{\odot2}-2A(g'(C)u)\) forces their entry at \(i\) to vanish.
Tests against the supported descendants of \(u\) then kill the
degree-four polynomial part of each row. Removing the origin line leaves a
nonzero \(M_5\) row strictly before \(i\). But the
[localized reverse cubic bound](DIRK14-TERMINAL-ONE-NULLITY.md#3-a-localized-reverse-cubic-bound)
gives five dimensions of \(M_6\) on \(i{:}19\), exhausting
\(\dim M_6=19-r_7=5\). As in the strict cut above, these tests
use no right-kernel equations after \(i\).

Now take a shortest crop \(1{:}n\) violating the claimed bound.
Restriction of its **modeled** kernel to \(Q=1{:}n-1\) loses a
nonzero column supported at \(n\). Thus \(n>1\), \(a_{nn}=0\),
and the column lifts to \(E_4^P\). If any grade-four column
vanishing on \(Q\) is nonpure, combining with this lift gives a
nonpure onset at \(n\), impossible by the preceding left-nullity
argument. Otherwise the restriction kernels on \(E_4^P,F_4^P\)
are identical. Hence \(r_4^Q=5+f_4^Q\), giving at least five
distinct clocks and \(f_4^Q\ge2\) by the same cropped cubic test
as in §3. Therefore \(\dim L^QE_4^Q\ge7-2=5\), whereas
\(\dim F_6^Q\le4\) because a nonzero pure grade-four column was
lost. This contradicts \(L^QE_4^Q\subset F_6^Q\).
On \(P\), \(5+f_4-\nu_4\le f_6=5\) gives the stated equality.

In particular at \(t=19\), \(\kappa=\dim\ker L=4\),
\(r_7=14\), and \(r_8=15\), the strict cut
\(15-r_6+\nu_6\ge7\), together with \(r_6\ge12\) and
\(\nu_6\le4\), gives \(r_6=12\), \(\nu_6=4\), \(f_6=5\), and
\(\sigma=1\). Thus this case excludes \(f_4\ge3\). It leaves
the \(f_4=2\) case open and is not an exclusion at width 20.

## A live anchor constrains the ordinary weight mask

Let \(S=\{i:b_i\ne0\}\) and \(d_j=\dim(F_j|_S)\) for the full,
ordinary order-fourteen real tableau. A live read at clock zero
or one that vanishes on \(F_7\) gives
\[
                         |S|\ge8+d_6+d_7.                         \tag{*}
\]
Indeed, \(\langle u,v\rangle_S=\sum_{i\in S}b_i u_iv_i\) is
nondegenerate. The scalar polynomials through degree six have their
full seven-dimensional positive Gram, by the moments through degree
twelve, and are orthogonal to \(F_6|_S\). Thus \(\dim(E_6|_S)=7+d_6\).
The actual shifted Legendre column \(L_7(c)|_S\) is orthogonal to
those scalar polynomials by degree-thirteen quadrature, and to
\(F_6|_S\) by the ordinary pure product of grades \(7,6\).
The same paid product gives \(F_7|_S\subset (E_6|_S)^\perp\).
Since \(L_7(0)=-1,\ L_7(1)=1\), the live anchor separates the
Legendre column from the projected pure space. This gives at
least \(d_7+1\) dimensions in the complement and proves (*).
No positivity of the individual weights is needed.

For a lower triangular \(C(2)\) tableau the literal first row
is zero and all pure columns vanish there, so \(b_1\ne0\) supplies
the anchor, even in the nonterminal chart. The seventh scalar split
is direct: a pure scalar polynomial \(p\) of degree at most seven
has \(p(0)=0\),
and \(p=xq\) gives the paid test \(\int_0^1xq^2=0\). In
particular \((e_6,e_7)=(13,15)\) means \((f_6,f_7)=(6,7)\)
in this scope.

In the width-20 terminal-one \(C(2)\) chart with \(b_{20}\ne0\),
\(c_{20}=1\) and \(f_6=6\), the
[cubic strict-growth argument](DIRK-LINEAR-WORD-BOUND.md#the-cubic-and-the-fourth-pure-space)
and the anchored scalar split give \(e_7\ge15\). The
[normalized terminal cap and mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank)
then give \(e_7=15,\ f_7=7,\ \mathbf e_{20}\in E_7\).
Pairing grades \(6+7\) makes \(F_6\) terminal-zero. The
[lower-unit two-detector cut](dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md#1-the-two-detector-invariant-cuts-and-a-broader-two-direction-origin-restriction)
uses the actual triangular projection and scalar moments, so
the unit step forces \(F_6\) noninvariant and \(F_7=F_6+CF_6\).
Thus \(F_7\) is terminal-zero and \(b_{20}\ne0\) supplies
the anchor without a first-weight assumption or full \(E_{11}\).
The low spaces and weights are unchanged by normalization.

In these width-20 \((f_6,f_7)=(6,7)\) cases, let \(Z\) be
the coordinate space of the \(z\) ordinary zero weights and put
\(h_j=\dim(F_j\cap Z)\). Substitution in (*) gives \(h_6+h_7\ge z+1\).
Thus \(z=0\) is impossible and at \(z=1\) the sole axis lies
in \(F_6\). If \(z=2\), then \(h_7=2,\ h_6\ge1\). Were
\(h_6=1\), then \(F_7=F_6+Z\) would be clock-invariant since
\(CF_6\subset F_7\) and \(CZ\subset Z\). The upper-unit part
of the same two-detector cut forbids this: projecting \(F_7\)
kills the scalar discrepancy, and \(AF_6\subset F_7\) leaves
at most one correction direction, against the two paid primitive
reads. Both actual grade advances hold in either anchor scope.
Thus for one or two zero weights every such axis is in \(F_6\).

In the normalized terminal case with \(t=19\), a zero weight in
these masks cannot be at row 1 (all pure reads there are zero)
or row 18. Indeed \(A\mathbf e_{18}\in F_7\) would give no read
at row 20, and \(b_{19}\ne0\) forces the only remaining retained
outgoing tap to vanish by ordinary pure annihilation. Deleting that
zero-weight row in the **normalized representative** would
contradict the [real width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md).
Its diagonal need not be zero, nor are the original pre-correction
taps asserted zero. This is a written rank restriction, not a
native or unrestricted width-20 exclusion.

### A sole zero weight cannot occupy row 17

In the same normalized terminal \(t=19\) case with \(f_6=6,f_7=7\),
suppose \(b_{17}\) is the only zero ordinary weight. Since
\(\mathbf e_{17}\in F_6\), the pure vector
\(u=A\mathbf e_{17}-a_{17,17}\mathbf e_{17}\in F_7\) is supported
on rows 18 and 19. If it is zero, delete row 17. Otherwise the
tests of \(u\) against \(1,c\) give two nonzero entries and a
common clock \(a=c_{18}=c_{19}\ne1\). The ordinary paid product
\(F_7\cdot E_6\) (grade \(7+6=13\)) then gives identical
\(E_6\) reads at those rows. Write \(B=b_{18}+b_{19}\).

* If \(B\ne0\), merge the adjacent pair using its \(b\)-weighted
  mean, keeping every other read. For \(j=18,19\), the normalized
  \(D_2=D_1=0\) equations give
  \[
  b_{18}a_{18,j}+b_{19}a_{19,j}=\tfrac{1-a}{2}b_j,\qquad
  b_{20}a_{20,j}=\tfrac{1-a}{2}b_j.
  \]
  Thus the pair-block mean and the only later row see the two
  columns through the same functional, and \(A\) descends to the
  lower triangular quotient. The mean preserves the seed and
  the output with merged weight \(B\). Each rooted product of
  total grade at most thirteen has at most one factor of grade
  greater than six; the other factors agree on the pair. This
  preserves all order-fourteen outputs by induction, contradicting
  width nineteen.
* If \(B=0\), \(u\) is proportional to the pair indicator. On
  \(S=\{b_i\ne0\}\), equality in (*) gives
  \((E_6|_S)^\perp=F_7|_S\oplus\mathbb R L_7(c)|_S\), with
  radical \(F_6|_S\) by the nondegenerate scalar block in \(E_6|_S\).
  The indicator is self-isotropic and orthogonal to the Legendre
  line, since the weights cancel at one clock. If it were outside
  \(F_6|_S\), it would span the extra pure line and thus belong to
  that radical, impossible. The sole dropped axis \(\mathbf e_{17}\)
  was already pure, so \(u\in F_6\) before restriction. The leading
  sixteen rows lose both pure columns and have sixth pure rank at
  most four. Their restricted \(w=(I-C)b\) retains the scalar
  moments through degree twelve and pure annihilation through six:
  rows 17 and 20 contribute zero, and the pair cancels on every
  scalar and \(E_6\) read. The
  [forward cubic proof](DIRK14-TWO-TERMINAL-ROWS.md#the-forward-cubic-on-the-prefix)
  uses only these measurements and the actual cropped \(C(2)\)
  stage identities to give pure sixth rank at least five.
  No full weighted rooted order on the crop is used.

### A cubic quotient rules out later zero weights

In any real ordinary lower triangular \(C(2)\) tableau of order
at least thirteen, a common \(A,C\)-invariant subspace \(K\subseteq F_6\)
satisfies \(\dim F_6-\dim K\ge5\). To see this, eliminate a
first-pivot basis of \(K\) separately on each clock fiber, then
read the nonpivot coordinates. The resulting \(T\), with kernel
\(K\), commutes with the clocks and each read uses only rows up
to that coordinate. Let \(E\) reinsert zeros at the pivots. Then
\(N=TAE\) is lower triangular and \(NT=TA\). The zero first row
is untouched, since all pure columns vanish there. Use the
retained clock \(Y\), the scalar seed \(v=T\mathbf1\), and
\(U_j=TF_j\). The seed need not be one away from the first row;
no multiplication of two quotient profiles is assumed.

The ordinary output descends since it kills \(K\). It integrates
\(Y^kv\) through degree twelve and kills \(U_6\).
The two exact primitive reads, the errors through input
degree five and the \(N,Y\) advances of \(U_j\) are inherited.
In particular \(U_3=\mathbb R d\), \(d=NY^2v-Y^3v/3\ne0\):
the second primitive read gives diagonal \(y_i/2\) at the
first \(y_iv_i\ne0\), so \(d_i=y_i^3v_i/6\).
The [cubic first-pivot argument](DIRK-LINEAR-WORD-BOUND.md#the-cubic-and-the-fourth-pure-space)
with \(Yv\) in place of \(c\) forbids a pure plateau by its
nonzero first moment. If \(\dim U_6\le4\), the four ranks
are \(1,2,3,4\). The squared hull gives at least seven
nonzero scalar pools of the descended functional, at least six
at nonzero clocks. Use the
[weighted two-detector and one-mark arguments](DIRK14-TERMINAL-ONE-NULLITY.md#3-a-localized-reverse-cubic-bound):
two or three support clocks of \(d\) make \(U_4\) or \(U_5\)
invariant against the detectors. One support clock allows the
first-pivot removal of \(d\); the primitive and commutator
corrections are paid by \(Nd,YNd,N^2d\) at grades four and
five, leaving at least five nonzero scalar clocks where the
weighted pre-quadrature test allows at most three. For at
least four support clocks the ranks give \(U_j=d\mathcal
P_{j-3}(Y)\). These are exactly the nine actual primitive
reads of the
[general-functional cubic chronology](dirk13-real-forward-grade-six-four-impossible/README.md),
with its ordinary moments and both pure annihilations. This
proves \(\dim U_6\ge5\).

### A grade-six supported-model cut

In the normalized real width-20 terminal-one chart of ordinary order
14, let \((\dim E_6,\dim E_7)=(13,15)\), \(b_{20}\ne0\) and \(c_{20}=1\).
For every proper leading crop \(Q=1{:}q\), write \(e_Q=\dim(E_6|_Q)\)
and \(f_Q=\dim(F_6|_Q)\). Then
\[
                      e_Q=\min(q,7+f_Q).
\]
If \(e_Q<q\), then \(\dim(E_7|_Q)>e_Q\) as well.
The proof uses neither \(C(2)\) nor \(t=19\) beyond the stated
normalization and ranks. It is a written result, not a width-20
exclusion or a new Lean certificate.

Use \(N=A^{\mathsf T},\ Y=I-C,\ w=Y\mathbf b\), and the terminal-zero
annihilator \(M_j^0=\operatorname{Ann}E_{13-j}\cap\{\lambda_{20}=0\}\),
in forward labels. The [terminal normalization and mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank)
give \(D_1=D_2=0\), a zero first row of \(N\) in reverse chronology,
and \(\mathbf e_{20}\in E_7\). Thus \(\dim M_6^0=5\).
The grade-six model map \(E_6\to\mathcal P_6\) is onto by the clock
columns; it is well-defined by testing the model of a zero vector
against itself with \(\mathbf b\), at grade at most twelve. Its kernel
is \(F_6\). If \(\mathbf e_{20}\in E_6\) has model \(g\), then its
pairing with \(g(C)w\) is zero on the tableau but equals
\(\int_0^1(1-x)g(x)^2\,dx\), paid at grade at most \(6+6+1=13\).
This makes the axis pure, contrary to \(b_{20}\ne0\). Hence
\(\dim M_7^0=6\).

**No invariant subspace can be lost from \(M_6^0\).** Suppose
\(0\ne K\subset M_6^0\) is preserved by \(N,Y\).
In reverse chronology, eliminate a first-pivot basis of \(K\)
separately on each clock (possible by \(Y\)-invariance), then read
the nonpivot coordinates. This gives a quotient map \(T\) with
kernel \(K\), reading each retained coordinate from itself and
earlier coordinates only. With \(S\) inserting zeros at the pivots,
\(ST\) differs from the identity by a map into \(K\).
Thus \(TNS\) is lower triangular in reverse order and intertwines
\(N\) via \(T\); the retained diagonal clock intertwines \(Y\).
The first reversed coordinate is unchanged because \(K\) is
terminal-zero. Since \(K\) kills \(\mathbf1\), ordinary summation
on the quotient preserves all summed reflected moments through degree
thirteen. The image flag \(TM_j^0\) still kills summation, has both
advances, and contains the reflected defects of \(T\mathbf b\), with
the first two zero. The first reversed row and clock are still zero
and its scalar weight is \(b_{20}\ne0\).
These are the structural hypotheses of the
[width-independent signed cubic obstruction](https://github.com/dzhang314/RKResearch/blob/e20de8fcd3624c9e9a06f37d63ad922dcf4b9893/ai-generated/research/dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md#1-a-genuinely-saturated-terminal-zero-cubic-flag-is-impossible-at-any-size),
which rules out \(\dim TM_6^0\le4\). No rooted order of a quotient
tableau is asserted.

**A deficient crop loses only pure columns.** If \(e_Q<q\), let
\(K_j\) be the subspace of \(M_j^0\) supported on \(Q\), for \(j=6,7\).
Then \(K_7\ne0\) by row deficiency and \(K_6\subset K_7\).
Equality would make the common space invariant by triangular
support and the grade advances, which the quotient argument forbids.
This also gives the strict \(E_7\) rank increase on \(Q\).
On the complementary suffix \(I\), the spaces \(U_j=M_j^0|_I\)
therefore coincide: the full ranks differ by one and at least one
more dimension is lost at grade seven. The common space is invariant
under the restricted \(N,Y\). It contains the two seeds
\(2D_2|_I=0,\ 3D_3|_I\), since suffix restriction commutes with
both reverse operators. The
[Lean two-seed lemma](https://github.com/dzhang314/RKResearch/blob/e20de8fcd3624c9e9a06f37d63ad922dcf4b9893/ai-generated/lean/RKCert/ReviewedNative/DIRKSeedReduction.lean#L25-L32)
puts \(w|_I\) in this space. If a grade-six column \(u\) supported
on \(I\) has model \(g\), then \(g(C)w|_I\in U_7\) kills \(u|_I\),
yet the paid pairing on the full tableau is again
\(\int_0^1(1-x)g(x)^2\,dx\) at grade at most thirteen.
Thus \(g=0\). The restriction kernels on \(E_6,F_6\) coincide,
so \(e_Q-f_Q=7\). Together with \(e_Q\le q,7+f_Q\), this proves
the formula.

Return to the normalized terminal \(t=19,\ f_6=6,f_7=7\) cell.
If \(u\in F_7\setminus F_6\) vanishes on a leading crop \(Q\), then
\(Q\) ends by row 18 because \(u\ne0\) and \(u_{20}=0\).
For nonempty \(Q\), \(F_7|_Q=F_6|_Q\) makes the latter invariant
under the cropped \(A,C\). The cubic first-pivot step puts \(c|_Q\)
in it, and clock invariance gives every \(P(c)|_Q\) with \(P(0)=0\).
Consequently \(E_6|_Q=E_7|_Q=\mathbb R\mathbf1\oplus F_6|_Q\).
The supported-model cut has \(e_Q-f_Q=1\), so \(e_Q=|Q|\le7\).

Now take either ordinary zero-weight row \(j\) in the one- or
two-zero mask. Its axis is in \(F_6\). A first later tap at
\(k>j\) exists, since otherwise literal deletion in the normalized
representative contradicts the
[width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md).
The \(A,C\)-orbit span of the axis is supported on
\(\{j\}\cup\{k,\ldots,20\}\) and has dimension at least two.
The cubic quotient bound says it cannot lie in \(F_6\).
A shortest escaping word lands in \(F_7\); subtract its \(j\)
entry times the pure axis. This is still outside \(F_6\) and
is supported from \(k\) onward. The leading-cut result gives
\(k-1\le7\). Thus every zero row is at most **7**, its first
later tap is at most **8**, and with two zero weights the first
is at most **6**. This restricts the indicated normalized chart;
it is not a width-20 exclusion.

If the last zero weight is at row 7, its tap is at row 8.
The above pure escape gives \(F_6|_{1:7}\) rank six, so \(F_6\)
restricts injectively on all longer crops. The formula gives full
\(E_6\) row rank through row 13, and the strict rank increase gives
full \(E_7\) row rank through row 14. On rows \(1{:}13\) the ordinary-live
restriction of \(E_6\) still has full row rank \(13-z\), where \(z\)
is the number of ordinary zero weights. Their axes belong to \(F_6\),
so the restricted pure rank is at most \(6-z\). At least seven
distinct ordinary-live clocks are therefore needed on that crop.

### Six ordinary-live clocks through row 11

In the normalized real width-20 lower triangular terminal-one \(C(2)\) chart of ordinary order 14 with \(b_{20}\ne0,\ c_{20}=1,\ t=19,\ (f_6,f_7)=(6,7)\), take the one- or two-zero ordinary weight mask with last zero weight at row 7. Then the first eleven rows contain **at least six distinct clocks of individually nonzero ordinary weights**. If any zero-weight clock in these rows has no live occurrence there, there are **at least seven distinct physical clocks**. No assertion about the signs or sums of a live clock's weights is made.

Use the [supported-rank conclusion](#a-grade-six-supported-model-cut) and the [ordinary weight mask](#a-live-anchor-constrains-the-ordinary-weight-mask): \(E_6\) has full row rank on \(Q=1{:}11\), and each ordinary zero-weight axis is in \(F_6\) (both axes in the two-zero case). Let \(Z\) be these \(z\) zero-weight indices and \(L=Q\setminus Z\). Then \(E_6|_L\) and \(E_7|_L\) both have dimension \(11-z\), whereas \(F_6|_L\) and \(F_7|_L\) have ranks at most \(6-z,7-z\) from the literal axes in the restriction kernels. At most four live labels is therefore impossible by the scalar-plus-pure decomposition.

Suppose there are five live labels. Let \(S_L\) be all clock functions on \(L\), and \(R\) the monic hull of the five labels. Both \(\mathcal P_6(c)|_L\) and \(\mathcal P_7(c)|_L\) equal \(S_L\), so
\[
 \dim(F_7|_L\cap S_L)\le (7-z)+5-(11-z)=1.
\]
For \(P=R,XR\), the input \(P(c)\) agrees throughout the entire leading crop \(Q\) with \(\sum_{j\in Z}P(c_j)\mathbf e_j\in F_6\). Lower triangularity gives the same \(A\)-read on \(Q\), and this read belongs to \(F_7|_Q\). The true primitive defect \(A P(c)-(JP)(c)\in F_7\) is paid because \(\deg P\le6\). Thus both \(JR\) and \(J(XR)\) evaluated on \(L\) lie in \(F_7|_L\cap S_L\). They are independent there: a vanishing combination would have five double roots, since its derivative is \((a+bX)R\), in degree at most seven. This contradicts the rank-one bound.

The argument uses the normalized physical \(A\) on the whole leading crop, not a tableau formed by deleting its zero-weight rows. Six physical clocks would all have to appear on live rows of \(Q\); an unconditional seventh clock among these eleven and the width-20 chart remain open.

### Two zero diagonals in rows 8 through 12

In the same normalized real \(t=19\) case with one or two zero
weights, the last at row 7, at least two of \(a_{88},\ldots,a_{12,12}\) vanish.
In particular the first of these zeros occurs by row 11. This is a
restriction on ordinary DIRK, which permits zero diagonals, not an
exclusion at width 20. We prove that the commutator on these five
rows has rank at most three.

Let \(H=1{:}7\) and \(I=8{:}12\). From the
[supported-model cut](#a-grade-six-supported-model-cut) we use only
\(\dim(F_6|_H)=6\) and full row rank of \(E_6\) through row 12;
we need no crop rank of \(E_7\). Globally \(f_6=6, f_7=7\).
By \(C(2)\), \(a_{11}^2=a_{11}^2/2\), so row one is zero.
Every stage column therefore has first entry equal to its scalar
model at zero. Models through grade seven are unique: a zero
column has model \(g=xq\), and pairing with \(q(c)\) gives
\(\int_0^1 xq(x)^2\,dx=0\) at grade at most \(7+6=13\).

For \(g\in x\mathcal P_6\), subtract from \(g(c)\) the unique
member of \(F_6\) agreeing with it on \(H\); the restriction of
\(F_6\) there is exactly the space with first entry zero. Denote
the resulting column restricted to \(I\) by \(P(g)\). Then
\(P(x\mathcal P_5)=\mathbb R^5\): prescribe zeros on \(H\) and
arbitrary values on \(I\) using \(E_6\), then take the scalar model.

Put \(X=C_{I,I}\), \(B=A_{I,I}\), and let \(u\) be the restriction
to \(I\) of a generator of the one-dimensional kernel of restriction
from \(F_7\) to \(H\). For \(g\in x\mathcal P_5\) there are linear
functionals \(\delta,\varepsilon\) such that
\[
 XP(g)=P(xg)+\delta(g)u,\qquad
 BP(g)=P(Jg)+\varepsilon(g)u.
\]
Indeed, before restriction both differences are pure through grade
seven and vanish on \(H\); triangularity lets us use the physical
block \(B\). For \(g\in x\mathcal P_4\) apply these identities twice.
Since \(xJg-J(xg)-J^2g=0\), we obtain
\[
 (XB-BX-B^2)P(g)\equiv
 \varepsilon(g)Xu-(\delta(g)+\varepsilon(g))Bu
 \pmod{\mathbb R u}.
\]
Neither advance requires a model of grade eight.

If \(P(x\mathcal P_4)\) has dimension five, the image of the
commutator lies in \(\operatorname{span}(u,Xu,Bu)\), as needed.
Otherwise it has dimension four. Choose nonzero \(g\in x\mathcal P_4\)
with \(P(g)=0\). It spans the kernel even on \(x\mathcal P_5\), so
\(P(xg)\ne0\) and hence \(\delta(g)\ne0\). The displayed congruence
then gives a nontrivial dependence among \(u,Xu,Bu\). The commutator
maps the four-dimensional space into at most two dimensions, again
giving rank at most three. If \(u=0\), only the first case is possible
and the commutator vanishes. Its diagonal entries are \(-a_{ii}^2\);
triangularity proves the claim.

### Independent advances and the middle kernel at last zero weight seven

In the same normalized last-zero-seven case, **\(f_5\le4\)** and
hence \(f_4\le3\) by strict pure growth. Moreover **the stage block
on rows \(8{:}13\) has nullity exactly one**, although at least two of
its diagonal entries vanish. This imposes a coupling condition, not
an exclusion of any pair of zero positions by itself.

Use \(H=1{:}7\). Restriction of \(F_6\) to \(H\) identifies it with
all head vectors having first entry zero. The two maps
\[
  F_6\longrightarrow F_7/F_6,\qquad f\longmapsto Cf+F_6,\quad
  f\longmapsto Af+F_6
\]
are independent: the first is nonzero by \(F_7=F_6+CF_6\) and
kills \(\mathbf e_7\in F_6\); the second does not kill it, since
\((A-a_{77}I)\mathbf e_7\) vanishes on \(H\) but not at row 8.
Both vanish on \(F_5\), proving the rank bound.

Let \(I=8{:}q\) for \(8\le q\le13\), \(B=A_{I,I}\), \(X=C_{I,I}\).
Write \(u\) for the restriction to \(I\) of the generator
\((A-a_{77}I)\mathbf e_7\) of the kernel of \(F_7\to F_7|_H\).
For \(1\le k\le7\) let \(p_k\) be the restriction to \(I\) of
\(\mathbf c^{\odot k}\) minus its unique \(F_6\) lift from the head.
Full row rank of \(E_6\) through 13 gives
\(\operatorname{span}(p_1,\ldots,p_6)=\mathbb R^{|I|}\).
The same two pure advances used for the five-row commutator give
\[
 Xp_k\equiv p_{k+1},\qquad Bp_k\equiv p_{k+1}/(k+1)
 \pmod{\mathbb R u}\qquad (1\le k\le6).
\]
If a row \(\lambda\) kills \(u\) and \(B\), it kills
\(p_2,\ldots,p_7\), hence \(\lambda X=0\). It therefore lives on
zero clocks. For any \(f\in F_6\), \(Cf\) differs from its unique
\(F_6\) head lift by a multiple of the global generator, so
\(\lambda\) kills the restriction of that lift. Take \(f\) with head \((0,1,1,1,1,1,1)^\mathsf T\).
Then \(Cf\) agrees with \(\mathbf c\) on \(H\), so \(\lambda p_1=0\)
as well. Thus \(\lambda=0\).

Consequently every such block has left nullity at most one and,
when singular, its left kernel pairs nontrivially with \(u\).
For \(q=12,13\) singularity follows from the two-zero-diagonal
result. For any consecutive zero positions \(i<j\) among the zero
diagonals of the block, with \(D=i+1{:}j-1\), one must have
\[
 a_{ji}-A_{j,D}(A_{D,D})^{-1}A_{D,i}\ne0,
\]
interpreted as \(a_{ji}\ne0\) if \(D\) is empty. Indeed eliminating
all nonzero diagonal positions leaves a strictly lower triangular
Schur complement on the zero positions with nullity one. Its first
row and last column vanish, so deleting them leaves an
invertible triangular matrix whose diagonal consists of these links.

There is also a clock restriction. On any single clock \(a\), a
row \(\lambda\) killing \(u\) satisfies
\(\lambda p_k=a^{k-1}\lambda p_1\) for \(1\le k\le6\). Such rows
therefore span at most a line, and at clock zero the head-lift
argument above leaves none. Hence in \(8{:}13\) each nonzero clock
appears at most twice and zero at most once.

### A further zero if both rows 8 and 9 have zero diagonal

In fact \(c_8\ne c_9\) and \(u_9\ne0\). To prove this use just
\(I=8{:}10\) in the preceding argument. Let \(r_i(k)=(p_k)_i\),
\(t_i=u_i/u_8\), and \(z_i=r_i-t_i r_8\) for \(i=9,10\). The three
rows \(r_8,z_9,z_{10}\) are independent on \(k=1,\ldots,6\).
For these six indices the advances give
\[
 z_i(k+1)=c_i z_i(k)+t_i(c_i-c_8)r_8(k),\qquad
 \frac{z_i(k+1)}{k+1}=a_{ii}z_i(k)+\sum_{j=8}^{i-1}h_{ij}r_j(k)
\]
with fixed scalars \(h_{ij}\).

Suppose \(t_9(c_9-c_8)=0\). Put \(x=c_9\); then \(x\ne0\), since
otherwise the row \(\mathbf e_9^{\mathsf T}-t_9\mathbf e_8^{\mathsf T}\)
would be supported on zero clocks and kill \(u\), impossible above.
So \(z_9(k)\) is a nonzero multiple of \(x^k\).
Writing \(n=k+1\), divide the three rows by \(v_n=x^n/n\).
The second advance for \(i=9\) puts \(v\) in the span of \(r_8,z_9\).
Thus \(z_9(k)/v_n\) is a nonzero multiple of \(n\) and
\(r_8(k)/v_n=\alpha+\beta n\) with \(\alpha\ne0\).

Put \(F_n=z_{10}(n-1)/v_n\),
\(a=c_{10}/x,\ d=a_{10,10}/x\), and
\(b+cn=t_{10}(c_{10}-c_8)(\alpha+\beta n)/x\).
The advances for \(i=10\) give
\[
 nF_{n+1}=(n+1)(aF_n+b+cn)\quad(2\le n\le6),\qquad
 (a-dn)F_n=P(n)\quad(2\le n\le7),
\]
where \(P\) has degree at most two and \(P(0)=-b\).

The row \(F\) cannot be affine on these six indices, by independence
from the scaled rows \(r_8,z_9\). Put \(Q(n)=a-dn\).
Eliminating \(F\) gives the polynomial identity
\[
 nP(n+1)Q(n)=(n+1)Q(n+1)\bigl(aP(n)+(b+cn)Q(n)\bigr).
\]
Indeed both sides have degree at most four and agree at all five
indices \(2,\ldots,6\), including any denominator zeros.

If \(b\ne0\), then \(P(0)\ne0\) and \(Q\not\equiv0\).
At \(n=-1\) the identity forces \(Q(-1)=0\), then at \(n=-2\)
it forces \(P(-1)=0\). Thus \(F_n=P(n)/Q(n)\) is affine throughout
\(2,\ldots,7\), impossible. Hence \(b=0\).
Since \(\alpha\ne0\), this means \(t_{10}(c_{10}-c_8)=0\) and
\(c=0\). As for row 9, \(c_{10}\ne0\) by the zero-clock argument,
and \(z_{10}\) is a nonzero geometric sequence. Thus \(Q\not\equiv0\)
and \(P\not\equiv0\), since \(F_n\) never vanishes.
Leading coefficients in the displayed identity force \(a=1\).
This makes \(z_{10}\) proportional to \(z_9\), a contradiction.

Finally, if \(a_{88}=a_{99}=0\), the compressed-link condition gives
\(a_{98}\ne0\). In the five-row commutator \(XB-BX-B^2\) the
entry at \((9,8)\) is then \((c_9-c_8)a_{98}\ne0\).
If all three diagonals at 10, 11, 12 were nonzero, this entry and
the three corresponding commutator diagonals would form a triangular
minor of size four, contradicting the rank-three bound. Thus at least
one further diagonal vanishes in \(10{:}12\).

### Placement when exactly two diagonals vanish in rows 8 through 12

In the same normalized last-zero-seven case, **a zero diagonal at
either 8 or 9 forces at least three zeros in 8:12**. If there are
exactly two zeros, the only remaining possibilities are:

* The pair is 10,11 or 11,12, with a common nonzero clock.
* The pair is 10,12. Write \(d=a_{11,11}\ne0\) and
  \(s=a_{12,10}-a_{12,11}a_{11,10}/d\ne0\). Then \(c_{11}\) differs
  from both endpoint clocks, and
  \[
  (c_{12}-c_{10})s+
  (c_{12}-c_{11})(c_{11}-c_{10})\frac{a_{12,11}a_{11,10}}{d^2}=0.
  \]
  In particular, the endpoints have equal clocks if and only if
  \(a_{12,11}a_{11,10}=0\).

These are necessary conditions, not realizability assertions.

Indeed, put \(I=8{:}12\), \(L=XB-BX-B^2\), and
\(W=\operatorname{span}(u,Xu,Bu)\) on this block. With exactly two
zeros, the three nonzero diagonals and the commutator bound give
\(\operatorname{rank}L=3\). The advance identities in the
[two-zero proof](#two-zero-diagonals-in-rows-8-through-12) give
\(L P(x\mathcal P_4)\subseteq W\). If \(P(x\mathcal P_4)\) has
dimension five, this inclusion is an equality. If it has dimension
four, the same proof gives \(\dim W\le2\), while restricting a
rank-three map to a hyperplane loses at most one rank. Thus again
there is equality. In both cases \(u,Xu\in\operatorname{im}L\).
Their projections on rows 8 and 9 are independent since
\(u_8u_9(c_9-c_8)\ne0\). Lower triangularity forces the leading
two-by-two block of \(L\) to be invertible, proving the first claim.

Eliminate the three nonzero diagonal positions of \(L\). The Schur
complement on the zero pair must vanish, since the three pivots
already exhaust the rank. By triangularity only positions strictly
between the two zeros can affect the surviving off-diagonal entry.
For adjacent zeros \(i<j\) this entry is
\((c_j-c_i)a_{ji}\), with \(a_{ji}\ne0\) by the middle-kernel link.
Their common clock is nonzero since zero occurs at most once.

For the pair 10,12 the entry is
\[
 (c_{12}-c_{10})a_{12,10}-a_{12,11}a_{11,10}
 +\frac{(c_{12}-c_{11}-d)(c_{11}-c_{10}-d)}{d^2}
 a_{12,11}a_{11,10}.
\]
Collecting terms gives the displayed identity. If the middle clock
equals either endpoint clock, then \(s\ne0\) forces all three equal,
contrary to the clock multiplicity bound. This also proves the last
equivalence.

If the dimension-four case above were to occur, it would have
a **monomial kernel**. The terminal constraint below excludes it. A nonzero \(g\in x\mathcal P_4\) with
\(P(g)=0\) spans the kernel even on \(x\mathcal P_5\). Both
\(P(xg)\) and \(P(Jg)\) are multiples of \(u\), the first nonzero
since \(xg\) is independent of \(g\). Hence \(Jg-\alpha xg\)
is proportional to \(g\) for some \(\alpha\). The lowest degree
forces the proportionality constant to vanish, so all nonzero
coefficients of \(g\) have the same exponent.

### The terminal axis excludes the monomial kernel

In the same normalized real width-20 terminal-one \(C(2)\) order-14
chart with \(b_{20}\ne0,c_{20}=1,t=19,(f_6,f_7)=(6,7)\) and one
or two ordinary zero weights, the last at 7, assume **exactly two
zero diagonals on 8:12**. Then \(p_1,\ldots,p_5\) are independent
on 8:12. In particular the commutator image is the three-dimensional
space spanned by \(u,Xu,Bu\). This is a written rank restriction,
not an unrestricted width-20 exclusion.

By the preceding placement proof it suffices to exclude
\(p_m=0\) for \(1\le m\le5\). We use the
[middle-kernel advances](#independent-advances-and-the-middle-kernel-at-last-zero-weight-seven)
on \(8{:}12\):
\[
 p_{k+1}=Xp_k+t_k u,\qquad
 Bp_k\equiv p_{k+1}/(k+1)\pmod{\mathbb R u}
 \quad(1\le k\le6).
\]
Also \(p_1,\ldots,p_6\) span this block, so \(p_m=0\) is the
only dependence up to scale.

**Which rows are generated by the clock advance?** For \(m\ge2\),
both \(Bp_{m-1}\) and \(Xp_{m-1}\) are multiples of \(u\).
A left kernel row of \(B\) pairs nontrivially with \(u\), giving
\(Bp_{m-1}=0\). Since \(a_{88}\ne0\) by placement, \((p_{m-1})_8=0\),
so \(Xp_{m-1}=0\) as well. Thus this nonzero column is supported
at the unique zero clock. Its first nonzero entry is at the last
zero diagonal: eliminating nonzero diagonals leaves a strictly lower
triangular two-by-two matrix with nonzero lower link. The adjacent
pairs have a common nonzero clock, leaving only 10 and 12, with
\(c_{12}=0\) and \(p_{m-1}\) a nonzero multiple of \(\mathbf e_{12}\).
If \(m\ge3\), apply the same left-kernel argument to \(Bp_{m-2}\)
on the singular block 8:10, where \(p_{m-1}\) vanishes. This forces
\((p_{m-2})_8=0\), hence \(Xp_{m-2}=p_{m-1}\) on 8:12, impossible
at 12.

Thus \(m=1,2\). Set \(N=6-m\), and take the first \(N\) rows
starting at 8: all of 8:12 for \(m=1\), but only 8:11 for \(m=2\).
On these rows \(p_1,\ldots,p_m\) vanish and \(p_{m+1},\ldots,p_6\)
span. Therefore \(t_m\ne0\) and \(u,Xu,\ldots,X^{N-1}u\) are
independent there. All \(N\) clocks are distinct and all \(N\)
entries of \(u\) are nonzero. For \(m=1\) this also excludes
both adjacent pairs, so in both cases \(a_{10,10}=0\). We do
not assume \(c_{12}=0\) for \(m=1\).

**The first three clocks determine the high coefficients.**
Write \(a=c_8,b=c_9,y=c_{10},D=m+2\), and put
\[
 T(z)=\sum_{j=0}^{N}(t_{m+j}/t_m)z^j,\quad
 H_n(x)=[z^n]\frac{T(z)}{1-xz},\quad
 Q_n=[z^n]\frac{T(z)}{(1-az)(1-bz)},\quad Q_{-1}=0.
\]
Then \((p_{m+1+n})_i=t_m u_i H_n(c_i)\) on the chosen rows
through \(n=N\). For \(x=b,y\), the sequences
\[
 \frac{H_{n+1}(x)-H_{n+1}(a)}{(x-a)(n+D)},\qquad 0\le n<N,
\]
are fixed linear combinations of \(Q_n,Q_{n-1}\). Indeed subtract
the row-8 primitive advance from that at the indicated row after
division by the respective entries of \(t_m u\). The common
correction cancels, and \(a_{10,10}=0\) leaves only
\(H_n(a)=Q_n-bQ_{n-1}\) and \(H_n(b)=Q_n-aQ_{n-1}\).
For \(x=b\) the first two entries thus give
\[
 Q_n/(n+D)=Q_n/D-Q_1Q_{n-1}/(D(D+1)).
\]
The sequence for \(x=y\) minus that for \(x=b\) similarly equals
\((y-b)Q_{n-1}/(D+1)\). At \(n=2\) this says
\((Q_1+y)/(D+2)=Q_1/(D+1)\). Hence \(Q_1=(D+1)y\), and the
recurrence gives \(Q_n=\binom{n+D}{D}y^n\), or
\[
 T(z)\equiv (1-az)(1-bz)(1-yz)^{-(m+3)}\pmod{z^N}.
\]
The last primitive comparison uses input \(p_6\) and output \(p_7\);
all pure corrections are paid through grade seven.

**Apply the terminal constraint.** The
[terminal mark](#a-live-anchor-constrains-the-ordinary-weight-mask)
gives \(\mathbf e_{20}\in E_7\). Its scalar model \(G\) satisfies
\(G(0)=0\) by the first zero row and
\(\int_0^1(1-x)x^jG(x)\,dx=0\) for \(0\le j\le5\):
the actual terminal clock is one and the largest product grade
is \(7+1+5=13\). Also \(\int_0^1G=b_{20}\ne0\).
Thus \(G/x\) is proportional to the monic degree-six orthogonal
polynomial for \(x(1-x)\,dx\). After scaling the marked column to
make its model monic, write \(G=\sum_k g_k x^k\). Its reciprocal is
\[
 G^*(z)=z^7G(1/z)=
 1-3z+\tfrac{45}{13}z^2-\tfrac{25}{13}z^3+
 \tfrac{75}{143}z^4-\tfrac9{143}z^5+\tfrac1{429}z^6,
\]
as checked by the six integrals.

Subtract the scaled terminal column from \(G(\mathbf c)\), then
subtract the \(F_6\) lift of its head. The result is in \(F_7\)
and zero on 1:7, hence a multiple of \(u\). Since the terminal
column vanishes on the chosen rows, \(\sum_k g_k p_k\) is a
multiple of \(u\) there. Dividing by \(t_m u_i\) shows that
\[
 \sum_{n=0}^{N}g_{m+1+n}H_n(x)-\mathrm{constant}
\]
is monic of degree \(N\) with precisely the \(N\) chosen clocks
as roots. Reversing its coefficients modulo \(z^N\) discards only
the constant. Thus
\[
 \prod_i(1-c_i z)\equiv G^*(z)T(z)\pmod{z^N},
 \qquad
 \frac{G^*(z)}{(1-yz)^{m+4}}
 \equiv\prod_{i\notin\{8,9,10\}}(1-c_i z)\pmod{z^N},
\]
where both products range only over the chosen rows. The second
product has degree at most \(N-3\). The coefficients of degrees
\(N-2,N-1\) on the left must therefore vanish.

For \(m=1\), up to nonzero factors these coefficients are
\[
 91y^3-117y^2+45y-5,\qquad
 2002y^4-3003y^3+1485y^2-275y+15;
\]
for \(m=2\) they are
\[
 91y^2-78y+15,\qquad 728y^3-819y^2+270y-25.
\]
The Euclidean remainders, starting with the larger degree and
ignoring nonzero factors, are respectively
\(66y^2-55y+10,5y-2,1\) and \(12y-5,1\). Neither pair has a
common root. This excludes both monomial kernels.

The six terminal moments and both Euclidean chains can be reproduced by
`python3 -B dirk14-terminal-monomial-replay.py`. No Lean theorem is claimed.

### The terminal axis excludes the pair 10,11

Retain the preceding exactly-two-zero-diagonal hypotheses. If the
zero diagonals are 10 and 11, their common clock \(y\) is nonzero.
On rows 8:11, \(L=XB-BX-B^2\) has rank two: the first two pivots
are nonzero and the lower-right two-by-two block vanishes by the
equal clocks. Its image contains \(u,Xu,Bu\) by projection of the
five-row image equality, so it equals \(\operatorname{span}(u,Xu)\).

Choose a nonzero row \(\nu\) supported on 10 and 11 killing \(u\).
Then \(\nu X=y\nu\), hence \(\nu L=0\) and \(\nu Bu=0\).
By the clock advance, \(\nu p_{k+1}=y\nu p_k\) through \(k=6\).
Since \(p_1,\ldots,p_6\) span, normalize to \(\nu p_k=y^k\).
Thus \(s_k=\nu Bp_k=y^{k+1}/(k+1)\) for \(1\le k\le6\).
The last value needed follows from the same paid advances:
\[
 0=\nu Lp_6=y s_6-s_7-s_7/7,
 \qquad s_7=y^8/8 .
\]
Indeed \(Xp_6\equiv p_7\) and \(Bp_6\equiv p_7/7\) modulo \(u\),
which \(\nu B\) kills. This uses no advance of \(p_7\).

Apply \(\nu\) and \(\nu B\) to the preceding terminal relation
\(\sum_k g_k p_k\in\mathbb R u\), valid on every middle row
independently of the monomial case. We obtain \(G(y)=JG(y)=0\).
This is impossible. Up to scale \(G(x)=xL_7'(x)\) for the shifted
Legendre polynomial \(L_7\), as follows from its orthogonality
or the displayed coefficients. Integrating
\((x(1-x)L_7')'=-56L_7\) from 0 to \(y\) gives
\(\int_0^y L_7=0\) since \(G(y)=0\). Thus \(JG(y)=yL_7(y)\),
forcing \(L_7(y)=L_7'(y)=0\), contrary to simplicity of its roots.

This leaves placements 10,12 and 11,12 for the next argument. This is a written exclusion of one placement,
not a width-20 exclusion.

### Two polynomial descents exclude exactly two zero diagonals

Continue in the normalized real order-14 width-20 terminal-one
\(C(2)\) chart with \(b_{20}\ne0,c_{20}=1,t=19,(f_6,f_7)=(6,7)\),
one or two ordinary zero weights, the last at 7.
Then **at least three diagonals vanish on 8:12**.
This is a written refinement of the placement result, not a
width-20 exclusion.

Suppose exactly two vanish. After the preceding exclusion only
10,12 and 11,12 are possible; in particular \(a_{12,12}=0\).
Write \(P_i(x^k)=p_k|_{8:i}\), extended linearly on polynomials
with zero constant term through degree seven. We use the two
advances in the form
\[
 P_i(xf)\equiv X_i P_i(f),\qquad
 P_i(Jf)\equiv B_i P_i(f)\pmod{\mathbb R u_i}
 \quad(\deg f\le6),
\]
where \(X_i,B_i,u_i\) denote the corresponding restrictions to
8 through \(i\). In this section a subscript on \(u\) in a span
denotes this restricted column. The terminal calculation gave
\(P_i(G)\in\mathbb R u_i\) for every such crop, independently of
any monomial assumption.

**The sextic.** Since \(p_1,\ldots,p_5\) are a basis, a unique monic
sextic \(q\) with zero constant term satisfies \(P_{12}(q)=0\).
It cannot be \(x^6\): the predecessor argument in the monomial
proof applies unchanged to \(p_6=0\), using only the advances of
\(p_5,p_4\). For any nonmonomial \(f\), the three polynomials
\(f,xf,Jf\) are independent: compare the lowest power first,
then use two distinct exponents of \(f\).
On the seven-dimensional space of anchored polynomials (zero
constant term) through degree seven, the kernel of \(P_{12}\)
modulo \(\mathbb R u_{12}\) has dimension \(7-(5-1)=3\).
It contains \(q,xq,Jq\), so
\[
 G\in\operatorname{span}(q,xq,Jq).
\]
In particular \(q_1\ne0\), writing polynomial coefficients as
subscripts, since \(G_1\ne0\).

**Pass to the quintic.** Choose the anchored polynomial \(r\)
through degree five with \(P_{12}(r)=\mathbf e_{12}\).
This \(r\) cannot be a monomial. Otherwise \(P_{12}(Jr)\)
would lie in \(\mathbb R u_{12}\) by the zero last diagonal, so
the monomial \(Jr\) belongs to \(\operatorname{span}(q,xq,Jq)\).
Its zero linear coefficient puts it in \(\operatorname{span}(xq,Jq)\).
A nontrivial combination of these two can remove at most one
exponent of \(q\), since its multipliers are \(a+b/(j+1)\).
Thus \(q\) would have at most two terms, so \(G\) would have at most
four, contrary to its seven nonzero coefficients.

Consequently
\(r,xr,Jr\) form a basis for the kernel of \(P_{11}\) modulo
\(\mathbb R u_{11}\) through degree six, of dimension
\(6-(4-1)=3\) by the same rank count. This kernel contains both
\(q\) and \(xq-7Jq\), the latter of degree at most six.
Thus \(r\) has degree five, and \(r_1\ne0\).

Put \(y=c_{12}\). Modulo \(\mathbb R u_{12}\) the images of
\(r,xr,Jr\) are respectively \(\mathbf e_{12},y\mathbf e_{12},0\);
the first is nonzero in this quotient by the entry at 8.
The coefficient of \(r\) in \(q\) is nonzero by its linear term,
so \(y\ne0\), and after rescaling \(q\) we have
\[
 q=(x-y)r+dJr,\qquad xq-7Jq=5yJr.
\]
Indeed the second left side has no linear term and its image
vanishes modulo \(\mathbb R u_{12}\), leaving only \(Jr\);
the quadratic coefficient gives \(5y\).
Comparing coefficients yields
\[
 (j-6)q_j=5yr_j,\quad
 yj(j-1)r_j=(j-6)(j+d)r_{j-1},\quad
 yj(j-1)q_j=(j-7)(j+d)q_{j-1}.
\]
The first identity holds through \(j=6\) with \(r_6=0\);
the second is used for \(2\le j\le5\), and the third for
\(2\le j\le6\), including \(q_6=(6+d)r_5/6\).
All \(q_1,\ldots,q_6\) and \(2+d,\ldots,6+d\) are nonzero:
a zero would propagate to \(q_6\). Also \(r_1,\ldots,r_5\)
are nonzero.

Write \(G=(a+bx)q+cJq\) and
\(R(j)=a(j-7)(j+d)+y(bj+c)(j-1)\). Then
\[
 G_j=\frac{q_j R(j)}{(j-7)(j+d)}\quad (2\le j\le6),
 \qquad
 \frac{G_j}{G_{j-1}}=\frac{(j-8)(j+7)}{j(j-1)}
 \quad(2\le j\le7)
\]
by the displayed terminal coefficients. Comparing successive
values gives
\[
 (j+d-1)R(j)=y(j+7)R(j-1)\quad(j=3,4,5,6).
\]
This is a polynomial identity of degree at most three.
Since \(R\not\equiv0\), leading coefficients give \(y=1\).
If 11,12 were the zero pair they would have this common clock.
A nonzero row \(\nu\) on the pair killing \(u\) then reads
\(\nu p_k=\mathrm{constant}\ne0\) through \(k=7\) by the clock
advance and spanning. The terminal relation would give \(G(1)=0\),
contrary to its coefficients. Only 10,12 remains.

**Pass to the quartic.** Since \(r\) has degree five, the first
four columns are a basis on 8:11. Take the anchored polynomial
\(h\) through degree four with \(P_{11}(h)=\mathbf e_{11}\).
If \(h\) is nonmonomial, then \(h,xh,Jh\) form a basis of the
kernel of \(P_{10}\) modulo \(\mathbb R u_{10}\) through degree
five, of dimension \(5-(3-1)=3\). It contains \(r,xr-6Jr\).
Thus \(h\) has degree four and \(h_1\ne0\).
Put \(\xi=c_{11},\delta=a_{11,11}\ne0\). Working modulo \(\mathbb R u_{11}\), using the three images
\(\mathbf e_{11},\xi\mathbf e_{11},\delta\mathbf e_{11}\), gives
\[
 r=(wx-\tau)h+vJh,\quad \tau=w\xi+v\delta\ne0,\qquad
 xr-6Jr=\alpha xh+\beta Jh,\quad \alpha\xi+\beta\delta=0 .
\]
Here \(\tau\ne0\) follows from \(r_1\ne0\); the second expansion
has no \(h\) term by its missing linear coefficient.
Set \(\ell_j=\alpha(j+1)+\beta\). Then
\[
 (j-5)r_j=\ell_j h_j,\quad \ell_1=4\tau,\qquad
 j(j-1)(\alpha+\tau)h_j=(j-5)(wj+v)h_{j-1}
 \quad(2\le j\le4).
\]
In particular \(\alpha\ne0\), since otherwise \(\beta=0\) by \(\delta\ne0\).
Substituting \(h_j=(j-5)r_j/\ell_j\) and using the preceding
recurrence for \(r\) with \(y=1\) gives
\[
 (wj+v)(\alpha(j+1)+\beta)=(\alpha+\tau)(j+d)(\alpha j+\beta)
 \quad(j=2,3,4).
\]
The divisions are legitimate by the first identity and
\(r_1,\ldots,r_4\ne0\). This quadratic identity at
\(j=-\beta/\alpha\) forces \(v=w\beta/\alpha\), contradicting
\(\tau=w(\xi+\beta\delta/\alpha)\ne0\).

**The monomial quartic exception.** For monomial \(h\) of exponent \(m\),
the same three-dimensional kernel through degree five on 8:10
contains \(x^m,x^{m+1},r\). These are independent since every
coefficient of \(r\) of degrees 1 through 5 is nonzero. Consequently
\(xr-6Jr\) must be proportional to \(r\) away from exponents
\(m,m+1\). Yet for \(j=2,3,4,5\), the ratios are
\[
 \frac{(j-6)r_{j-1}}{j r_j}=\frac{j-1}{j+d}.
\]
They are all distinct: the degree immediately below the leading
degree in \((j+d-1)R(j)=(j+7)R(j-1)\) gives
\(d=8-\deg R\), in particular \(d\ne-1\).
At least two of these four ratios must agree, impossible.

This exhausts the two-zero placements. The highest input advanced
was the sextic, so no grade-eight advance or new order hypothesis
was used.

Run `python3 -B dirk14-sextic-descent-replay.py` with SymPy to check
the scalar identities. This is a written proof, not a Lean certificate.

### Three or more zeros: the Newton comparison

In the normalized real terminal-one order-14 width-20 \(C(2)\)
chart with \(b_{20}\ne0,c_{20}=1,t=19,(f_6,f_7)=(6,7)\), one or
two ordinary zero weights, the last at 7, suppose **at least three
diagonals vanish on 8:12**. Then \(p_1,\ldots,p_5\) are independent,
and the sextic spanning the kernel through degree six is not a
monomial.

As before, a dependence among the first five would be monomial:
if \(P(g)=0\) in anchored degree at most five, then both
\(P(xg),P(Jg)\) lie on the line of \(u\), so a combination of
\(xg,Jg\) lies in the one-dimensional kernel through degree six.
Comparing lowest degrees and then exponents gives the claim.
We exclude \(p_m=0\) for \(1\le m\le6\).

For \(m\ge2\), the advances give \(Bp_{m-1},Xp_{m-1}\in\mathbb R u\).
By the left-kernel property \(Bp_{m-1}=0\). In a singular leading
block, any nonzero right kernel vector starts at its last zero
diagonal: after eliminating nonzero diagonals the consecutive lower
links are nonzero. Thus \((p_{m-1})_8=0\), since the last zero
position \(l\) is at least 10. Hence \(Xp_{m-1}=0\), and uniqueness
of the zero clock forces \(c_l=0\) and \(p_{m-1}\) supported only
at \(l\). If \(m\ge3\), repeat the argument on the crop ending
just before \(l\), which still has at least two zero diagonals.
Since \(p_{m-1}\) vanishes there we get \((p_{m-2})_8=0\).
Thus \(Xp_{m-2}=p_{m-1}\) on 8:12, impossible at \(l\).

For \(m=1\), use all five rows. For \(m=2\), omit \(l\) for the
spanning argument only. The \(N=6-m\) columns \(p_{m+1},\ldots,p_6\)
span these \(N\) rows. As in the first terminal calculation,
\(t_m\ne0\), the retained clocks are distinct and the retained
entries of \(u\) are nonzero. For \(m=2\) the omitted clock is
zero and unique, and \(u_l\ne0\) by the middle-kernel zero-clock
property. Thus all five clocks are distinct and all entries of \(u\)
are nonzero in either case. All subsequent operations on the
triangular block use the **original rows**, not a matrix with \(l\)
deleted.

**Why the third diagonal must vanish.** Keep the preceding notation
\(D=m+2\), \(T(z)=\sum_{j=0}^N(t_{m+j}/t_m)z^j\),
\(H_n(x)=[z^n]T(z)/(1-xz)\), and put \(h_i=[z^i]T\).
Thus \((p_{m+1+n})_i=t_m u_i H_n(c_i)\) on all five rows
through \(n=N\). Conjugate \(B\) by the diagonal of \(u\):
\(\widetilde B=\operatorname{diag}(u)^{-1}B\operatorname{diag}(u)\).
The primitive advances say that on polynomials of degree at most
\(N-1\) the linear map
\[
        F H_n=H_{n+1}/(n+D)+\text{a constant depending on }n
\]
intertwines evaluation at these five clocks with \(\widetilde B\).
This just defines \(F\) on a monic basis, using the actual
correction constants from the advances.

Write \(x_i=c_{7+i}\). For \(j=2,3\), let
\(U_j(x)=\prod_{i=1}^j(x-x_i)\).
By triangularity \(FU_j\) vanishes on these \(j\) distinct clocks.
Its leading term gives
\[
 FU_j=U_j(x)(x-\rho_j)/(j+D).
\]
Comparing the next two coefficients gives
\[
 \sum_{i=1}^j x_i+h_1=(j+D-1)\rho_j,\qquad
 \sum_{i=1}^j x_i^2+2h_2-h_1^2=(j+D-1)\rho_j^2.
\]
Indeed, writing \(S=\sum_{i\le j}x_i\) and
\(E=\sum_{i<k\le j}x_ix_k\), the first three coefficients
of \(U_j\) in the descending \(H\)-basis are
\(1,-S-h_1,E-h_2+(S+h_1)h_1\).
The lowest power being compared after applying \(F\) is
\(x^{j-1}\), so none of its unknown constants enter.
Subtracting the identities for \(j=2\) from those for \(j=3\)
gives
\[
 (D+1)\rho_2+x_3=(D+2)\rho_3,\qquad
 (D+1)\rho_2^2+x_3^2=(D+2)\rho_3^2.
\]
Thus \(x_3=\rho_2\). Evaluating \(FU_2\) at \(x_3\) now gives
\(a_{10,10}=0\) since \(U_2(x_3)\ne0\).

We may therefore use the first-three-row calculation of the
terminal proof, with \(a=c_8,b=c_9,y=c_{10}\). It gives
\[
 T(z)\equiv (1-az)(1-bz)(1-yz)^{-(m+3)}\pmod{z^N}.
\]
The terminal polynomial still has the \(N\) retained clocks as
roots because precisely on these rows the first \(m\) columns
vanish. If all first three clocks are retained, the same two
Euclidean contradictions apply. Otherwise \(m=2,l=10\) and
\(y=0\). Cancelling just the two factors at \(a,b\) now gives
\[
 G^*(z)\equiv(1-c_{11}z)(1-c_{12}z)\pmod{z^4},
\]
impossible since the cubic coefficient is \(-25/13\).
The highest Newton input was \(H_3\), corresponding to
\(p_{m+4}\) of index at most six. No grade-eight advance is used.

Run `python3 -B dirk14-newton-comparison-replay.py` to reproduce the two
coefficient comparisons and the variance identity.

### Exclusion of the normalized last-zero-seven chart

In fact there is **no** normalized real terminal-one order-14
width-20 \(C(2)\) tableau with \(b_{20}\ne0,c_{20}=1,t=19\),
\((f_6,f_7)=(6,7)\), one or two ordinary zero weights and the last
at 7. Thus, within those one- or two-zero masks, the last zero
weight occurs by row 6. This is not a general width-20 exclusion.

**The last diagonal in 8:12 cannot be nonzero.** Work on 8:12,
writing \(W=\operatorname{span}(u,Xu,Bu)\). The first five columns
are a basis, so the paid commutator identity gives
\(\operatorname{im}L\subseteq W\); equality is not needed.
If \(a_{12,12}\ne0\) then \(L\mathbf e_{12}=-a_{12,12}^2\mathbf e_{12}\),
so restricting \(W\) to 8:11 leaves at most two dimensions.
These are exactly the span of the restricted \(u,Xu\), since
they are independent already on 8:9. Consequently the columns of
the restricted commutator indexed by 10 and 11 vanish: both vanish
at 8,9 by triangularity. This forces \(a_{10,10}=a_{11,11}=0\);
the nonzero link \(a_{11,10}\) and the zero commutator entry
at \((11,10)\) give \(c_{10}=c_{11}\ne0\).
The proof excluding the pair 10,11 now applies verbatim from the
choice of \(\nu\) onward. Indeed the restricted image is contained
in \(\operatorname{span}(u,Xu)\), as is the restricted \(Bu\);
these are exactly the hypotheses used to give \(G(y)=JG(y)=0\).

**Nor can that diagonal be zero.** The sextic and quintic steps of
the polynomial descent use only the basis, the nonmonomial sextic
and \(a_{12,12}=0\), not the number of zeros. They give
\(c_{12}=1\). No other middle clock equals 1, since applying a
nonzero row on the two copies killing \(u\) would force \(G(1)=0\)
by the same argument as in the quintic step. The monomial quartic
exception is likewise independent of the diagonal at row 11.
If \(\delta=a_{11,11}\ne0\) the nonmonomial quartic contradiction
also applies unchanged.

Suppose finally \(\delta=0\). In the notation of that step,
\(\tau=w\xi+v\delta\ne0\) implies \(\xi=c_{11}\ne0\), so
\(\alpha\xi+\beta\delta=0\) gives \(\alpha=0\), with
\(\beta=4\tau\ne0\). The same coefficient comparison is valid:
each \(\ell_j=\beta\ne0\), and no division by \(\alpha\) was
used before the polynomial identity. That identity now gives
\[
 (wj+v)\beta=\tau(j+d)\beta .
\]
Thus \(w=\tau\), forcing \(\xi=1\), the forbidden repetition.
This exhausts the chart. The argument is written, not a Lean
certificate.

## Chronological pure pivots remove the weight-mask hypothesis

**Claim.** An ordinary real lower triangular order-14 tableau of
width 20 with \(C(2), b_{20}\ne0, c_{20}=1\) cannot have \(f_6=6\).
The argument is written, not a Lean certificate. It does not
exclude terminal-one tableaux with smaller sixth pure rank, or
nonterminal tableaux.

Assume \(f_6=6\). The [terminal normalization and mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank)
preserve the original low data and order, put \(D_1=D_2=0\),
and give \(e_7\le15\), with \(\mathbf e_{20}\in E_7\) at equality.
The argument of [the live anchor](#a-live-anchor-constrains-the-ordinary-weight-mask)
*before* the weight-mask split gives \(e_6=13,e_7=15,f_7=7\):
the literal first row is zero by \(C(2)\), so the scalar split
through seven is direct by testing \(g=xq\) against \(q\);
the pure rank increases strictly by the
[cropped cubic argument](DIRK-LINEAR-WORD-BOUND.md#the-cubic-and-the-fourth-pure-space).
In particular \(\mathbf e_{20}\in E_7\).
The [supported-model formula](#a-grade-six-supported-model-cut)
therefore applies:
\[
 \dim(E_6|_Q)=\min(|Q|,7+\dim(F_6|_Q))
\]
on every proper leading crop. These inputs require no value of
\(t\), no bound on the number of zero weights and no specified
location of a zero weight.

**Project along the pure columns, in stage order.** Scanning
physical rows 2 through 20, select as pivots the rows whose
evaluation functional on \(F_6\) is independent of those previously
selected. There are six, since pure columns vanish at row 1.
For a column \(v\), let \(\widehat v\) be the member of \(F_6\)
agreeing with \(v\) on those pivots. Retain the remaining rows
other than 1 in their original order. Write \(\pi v\) for the
restriction of \(v-\widehat v\) to the retained rows, and let
\(S\) reinsert zeros at row 1 and the pivots. Then
\[
 \pi S=I,\qquad S\pi v=v-\widehat v\quad(v_1=0).
\]
Every retained row of \(\widehat v\) depends only on earlier
pivot values, by the pivot rule. Thus \(\pi\) is causal,
\(B=\pi A S\) is lower triangular, and \(X=\pi C S\) is the
retained diagonal clock. This is not an RK tableau formed by
deleting stages. In particular no commutator of the original
tableau is being restricted to nonconsecutive rows.

Let \(Q\) end at the \(k\)-th retained row, \(1\le k\le6\).
Then \(|Q|=1+\dim(F_6|_Q)+k\le13\). The supported-model formula
gives full row rank of \(E_6\) there. In particular the six
columns \(p_j=\pi\mathbf c^{\odot j}\), \(1\le j\le6\), span
the first six retained coordinates. Indeed prescribe an arbitrary
target there and zeros at row 1 and the intervening pivots in
\(Q\), using \(E_6\). Its pure part dies under \(\pi\), and
its scalar model has zero constant term by its first entry.
The prescribed retained values survive no matter how the column
continues after \(Q\). In the contiguous special case of pure rank
six through row 7 the pivots are exactly 2 through 7, so this gives
full \(E_6\) rank through row 13 in physical coordinates.

Write \(u\) for a generator of the line \(\pi F_7\); it is a line
since \(\ker(\pi|_{F_7})=F_6\) by the zero first entry.
Also put \(p_7=\pi\mathbf c^{\odot7}\). For \(1\le k\le6\),
\[
 Xp_k\equiv p_{k+1},\qquad Bp_k\equiv p_{k+1}/(k+1)
 \pmod{\mathbb R u}.
\]
Indeed \(S p_k=\mathbf c^{\odot k}-\widehat{\mathbf c^{\odot k}}\);
the two advances of the subtracted lift lie in \(F_7\) and the
true primitive defect of the clock power is in \(F_{k+1}\subset F_7\).
Likewise \(P(G)=\sum_j g_j p_j\in\mathbb R u\) on the first
six retained coordinates: the scaled terminal column with model
\(G\) has zero projection there by causality. The same polynomial
\(G\) is determined before projection by the first zero row
and the terminal weighted moments of grades at most \(7+1+5=13\).

**The first retained entry and zero clocks.** Choose \(f\in F_6\)
equal to one on the six pivots. The column
\(Cf-\widehat{\mathbf c}\in F_7\) vanishes at the pivots and
at row 1. On every retained zero clock its entry equals that
of \(p_1\). Thus \(p_1\) agrees there with a single multiple
of \(u\). In particular, every row supported on zero clocks
and killing \(u\) kills \(p_1\) and hence every \(p_k\) through
six by the clock advance.

The first entry of \(u\) is nonzero. Otherwise at the first
retained clock \(x\), with diagonal \(d\) of \(B\), the entries
\(v_k\) of \(p_k\) satisfy
\(v_{k+1}=xv_k=(k+1)dv_k\) for \(1\le k\le6\).
Spanning gives \(v_1\ne0\), so the zero-clock observation gives
\(x\ne0\). Now \(x=2d=3d\), impossible. In the contiguous special
case this also proves that no member of \(F_7\setminus F_6\)
can vanish through row 8: its projection is a nonzero multiple
of \(u\), and its first projected entry would have to be zero.

**Transfer of the obstruction.** For clarity label the first
six retained rows 8 through 13 in the preceding algebra, not in
the physical tableau. All matrices below are the corresponding
leading blocks of \(X,B\). Here are the dependencies.

* A row \(\lambda\) on a leading block killing both \(B\) and
  \(u\) kills \(p_2,\ldots,p_7\) by the primitive advance,
  hence \(\lambda X=0\) by the clock advance and spanning.
  The zero-clock observation kills this row. Thus singular leading
  blocks have nullity one, their left kernel pairs with \(u\),
  and the consecutive Schur links are nonzero as before.
  A row on one clock \(x\) killing \(u\) reads
  \(\lambda p_k=x^{k-1}\lambda p_1\); hence multiplicity is at
  most two, and at zero at most one.
* The [leading three-row calculation](#a-further-zero-if-both-rows-8-and-9-have-zero-diagonal)
  uses only the two advances through input six, row independence,
  the first nonzero entry of \(u\), and the zero-clock observation.
  It gives distinct first two clocks and nonzero second entry
  of \(u\). The [five-row commutator calculation](#two-zero-diagonals-in-rows-8-through-12)
  applies to \(L=XB-BX-B^2\) by the two advances, spanning and
  \(xJ-Jx-J^2=0\) alone. Thus there are at least two zero
  diagonals. No assertion about \(f_5\), or physical axis in
  \(F_6\), is used.
* The placement, monomial and Newton arguments use only these
  facts and the projected terminal relation. They give a basis
  \(p_1,\ldots,p_5\) on the first five retained rows and exclude
  a monomial sextic there. The projected commutator image argument
  and the sextic and quartic descents then exclude both possibilities
  for the last of these five diagonals, exactly as above.

This contradiction removes the entire stated sixth-rank case.

### A literal zero first row

The same exclusion of \(f_6=6\) holds without assuming \(C(2)\) if the
original first row is zero (equivalently \(a_{11}=0\)). This is a
condition on the physical tableau, not a row added by padding.
The normalization preserves the abscissae and lower triangularity,
so the first row remains zero. The
[original rank ingress](dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives)
gives the strict advance \(f_7>f_6\) without \(C(2)\).
The zero first row is what gives the direct scalar split and the
zero constant of the terminal model in the proof above; no later
step needs the quadratic stage condition.

In fact in this literal-zero-first-row case \(f_6=5\) and \(C(2)\)
follows. The direct seventh scalar split and \(e_7\le15\) give
\(f_7\le7\); strict growth gives \(f_6\le6\), and the exclusion
above rules out equality. The same rank ingress gives
\(f_6\ge f_3+4\), with \(f_3\ge1\) and \(f_3\ge2\) if \(C(2)\)
fails. These force \(f_6=5\) and \(C(2)\). The conclusion remains
limited to real width 20, ordinary order fourteen, and
\(b_{20}\ne0,c_{20}=1\). It is written, not Lean-verified.

## A width-free cut at a one-dimensional seventh advance

The [shared primitive-advance lemma](DIRK14-PRIMITIVE-CORE.md)
gives a separate route that needs neither a zero first row nor
\(C(2)\). For an ordinary order-fourteen lower-triangular tableau
over any characteristic-zero field with \(f_7=f_6+1\), the scalar
split at grade seven is direct; if \(b_s\ne0,c_s=1\), the terminal
axis is not in \(E_7\). Neither statement assumes width 20. This
does not exclude a two-dimensional seventh advance.
