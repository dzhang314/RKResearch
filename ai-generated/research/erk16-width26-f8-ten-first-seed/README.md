# The real width-26 midpoint of pure rank ten: first-seed restrictions

Let an original strictly explicit 26-stage Runge–Kutta tableau over the real numbers have ordinary rooted order sixteen. Use the actual pure and full grade-\(j\) spaces \(F_j,E_j\), where rooted grade is tree size minus one, and write \(f_j=\dim F_j\). Assume \(f_8=10\). Let \(\mathbf c=A\mathbf 1\), \(\mathbf y=\mathbf 1-\mathbf c\), \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), and \(N=A^\mathsf T\). Define the actual first reverse seed and actual monomial adjoints by
\[
   \mathbf r_i\coloneqq(i+1)N Y^i\mathbf b-Y^{i+1}\mathbf b ,
   \qquad \mathbf s\coloneqq \mathbf r_0 .
\]
Suppose \(\mathbf s\ne0\), and let \(n\) be the number of distinct numerical clocks on its nonzero physical sites. Then \(n=1,2\), or \(n\ge16\). This holds without a literal terminal-clock assumption. At \(n\ge16\) the full high-grade flags are the exact polynomial annihilators described below.

## 1. Actual reverse ranks and the forbidden intermediate label counts

Let \(L_j\) be the actual monomial reverse flag. The [paid reverse flag](../../lean/RKCert/ReviewedNative/ReverseFlag.lean) has \(\mathbf r_i\in L_i\), \(YL_j+NL_j\subseteq L_{j+1}\), \(L_j\subseteq E_{14-j}^\perp\) and strict rank growth through \(L_6\). The [midpoint separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean) gives \(\dim E_8=10+9=19\). Since \(L_0=\mathbb R\mathbf s\) and \(\dim E_8^\perp=7\), necessarily
\[
    \dim L_j=j+1\quad(0\le j\le6),\qquad L_6=E_8^\perp.
\]
For \(k\le n\) let \(B_k\) be the span of \(\mathbf s,Y\mathbf s,\ldots,Y^{k-1}\mathbf s\). Its rank is \(k\) by polynomial interpolation on the actual nonzero sites. The full band \(B_n\) is the span of the individual signed fibre rows, and hence is \(Y\)-invariant.

If \(3\le n\le6\), then \(B_n=L_{n-1}\). Apply the [arbitrary-target ordered Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) in reversed physical order to the invariant \(B_n\) inside \(L_n\). This target contains \(NB_n\) and all true primitive discrepancies of input degree at most three: their monomial credits are \(\mathbf r_0,\dots,\mathbf r_3\) up to nonzero scalar denominators, hence are in \(L_n\). The [signed reverse detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean) supplies at least two failed nonzero clock blocks: the invariant band annihilates the constant because it is a paid subspace of \(L_6\). The gain is at least two, whereas \(\dim L_n-\dim L_{n-1}=1\).

For \(n\ge7\) we have \(B_7=L_6\), and \(L_5\subseteq E_9^\perp\) of rank six gives \(\dim(E_9/E_8)\le1\). It follows that the image of \(N B_7\) modulo \(B_7\) has rank at most one: it is the dual restriction of \(A:E_8\to E_9\) to the quotient, using \(B_7=E_8^\perp\). For \(n=7,8,9\) use the invariant \(U=B_n\) with
\[
                   Z=B_n+N B_n+\mathbb R\mathbf r_7 .
\]
Its primitive credits through degree seven are paid (\(\mathbf r_0,\ldots,\mathbf r_6\in B_7\)); \(B_n\) kills the constant because its first-seed scalar marks through degree eight are paid. The same reverse detector now supplies four failed blocks. The genuine gain is therefore at least four, while
\[
       \dim Z-\dim B_n\le 1+(n-7)+1=n-5 .
\]
This excludes \(n=7,8\).

For \(n\ge9\), all succeeding high-grade annihilators are exact:
\[
            E_j^\perp=B_{15-j}\quad(8\le j\le14),
                \qquad E_{15}=\mathbb R^{26}.
\]
Indeed \(B_{15-j}\) has the displayed rank and annihilates \(E_j\) by its true clock-mark grade \(2+(14-j)\) in the order-sixteen product. Such a proper initial band is not \(Y\)-invariant when \(n\ge9\). Thus \(E_j+C E_j\) strictly grows, and \(B_{14-j}\subseteq E_{j+1}^\perp\) supplies the matching cap. The start is \(E_8^\perp=B_7\). For \(9\le n\le15\) the true scalar moments of \(\mathbf s\) through degree fourteen also imply that its signed numerical pool at every seed label is zero. Each such fibre has at least two physical nonzero seed entries. Thus \(2n\le26\), or \(2n\le25\) if the terminal clock is \(1\), since \(s_t=-y_t b_t=0\) there.

## 2. Nine labels give exact reverse excess

At \(n=9\), equality in the rank comparison for \(Z\) says that \(NB_7\) has exactly one image direction modulo \(B_9\), that \(N(Y^7\mathbf s)\) and \(N(Y^8\mathbf s)\) each contribute a further independent direction, and that \(\mathbf r_7\notin B_9+NB_9\). Consequently
\[
 \dim(B_8+NB_7+\mathbb R\mathbf r_7)=10,\qquad
 \dim(B_9+NB_8+\mathbb R\mathbf r_7)=12 .
\]
The first annihilates \(E_7\) and the second \(E_6\): use the actual clock-mark degree \(2+(k-1)\) for \(B_k\), the actual inclusions \(AE_7\subseteq E_8,\ AE_6\subseteq E_7\), and the true \(\mathbf r_7\) credit. The separation formula gives \(\dim E_7=f_7+8\) and \(\dim E_6=f_6+7\), so \(f_7\le8,\ f_6\le7\).

## 3. Nine labels force an impossible forward carrier

We no longer impose any terminal-clock or terminal-axis assumption. Assume \(n=9\), so all signed first-seed pools vanish and the physical seed count \(m\) is at least eighteen. Write \(k=26-m\le8\) for the number of offseed sites; \(z,h\) are their individually silent and individually live counts for \(\mathbf b\). Let \(r\) be the number of numerical seed fibres with nonzero ordinary pooled mass \(B\). The \(h+r\) sources include every original contribution to the ordinary scalar quadrature through degree fifteen. Accordingly \(h+r\ge8\): otherwise the square of the hull of the surviving ordinary pools would have zero quadrature and strictly positive integral. If \(h+r=8\), all sources must be numerically distinct and survive; none can sit at \(0\), because \(X\) times the square of the hull of the seven other pools has degree fifteen, zero quadrature, and strictly positive integral. No assumption on the location or sign of any other clock or weight is needed.

For every actual \(\mathbf v\in F_6\), the relation \(\mathbf s\odot\mathbf v\in B_7=E_8^\perp\) follows from the product budget \(2+6+8=16\). Thus its seed trace is the uniform evaluation of a polynomial \(Q\) of degree at most six. We also have \(\mathbf b\odot\mathbf v\in B_7\) from \(1+6+8\le16\). Summing the latter fit over an original seed fibre with \(B\ne0\) proves that \(Q\) vanishes there, because the signed first-seed pool is zero. Further, every \(F_6\) vector vanishes at every individually live offseed site: its literal axis is in \(E_8\), since \(B_7\) is seed-supported, and the same ordinary product applies. The original origin is a zero anchor for all pure vectors.

We first record the forward obstruction. Suppose a clock-invariant space \(G\subset F_8\) supported on individually silent sites contains \(F_6\). Since \(f_6\ge6\) and \(f_7\le8\), \(F_6\) cannot itself be invariant. If it were, the actual \(AF_6\subset F_7\) and degree-at-most-five primitive discrepancies in \(F_6\) would force \(f_7\ge f_6+3\ge9\) by the paid ordered Hermite gain. Thus the actual \(W_7=F_6+C F_6\subseteq G\cap F_7\) has rank at least seven. The actual target
\[
        G+AG+\operatorname{span}\left\{
           A P(\mathbf c)-\left(\int_0^X P\right)(\mathbf c):
                                     \deg P\le7\right\}
\]
has rank at most \(f_8+\dim G-\dim W_7\le\dim G+3\), since \(A W_7\subseteq F_8\) and the genuine primitive discrepancies here are in \(F_8\). The gain four requires rank at least \(\dim G+4\), a contradiction.

For these uses, the [paid forward primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) puts degree-\(d\) primitive discrepancies in \(F_{d+1}\). Each invariant space just used is supported on individually silent coordinates, so it cannot match the constant on any clock block with nonzero ordinary pooled mass. At least eight such pools are required by the preceding quadrature test, at least seven with nonzero clock. Thus the [ordered Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) applies with three or four failed blocks and the indicated primitive degree limit.

It remains to produce such a \(G\) without assuming its existence. If \(r\ge7\), the uniform degree-six fit \(Q\) is identically zero, so \(F_6\) lies in the span of the original silent offseed axes other than the anchor. Take that whole span as \(G\). It is in \(E_8\) by the support of \(B_7\); it kills the anchor and all ordinary scalar probes, which cut out \(F_8\) in \(E_8\) by graded separation. Thus \(G\subset F_8\), contradiction.

Now suppose \(r\le6\). For \(h+r\ge9\) set \(\tau=\epsilon=0\). For \(h+r=8\), set \(\tau=1,\epsilon=0\) if the origin is offseed, and \(\tau=0,\epsilon=1\) if it is onseed. The origin has clock zero, so in the latter eight-source case it is either offseed silent or in a pooled-dead seed fibre, as shown above. Thus the offseed restriction kernel has dimension at most \(z'=z-\tau\). Let \(J\) be the monic hull of the \(r\) living seed labels and also the origin label if \(\epsilon=1\), and put \(u=r+\epsilon\le7\). All original seed restrictions are uniform with \(Q\) divisible by \(J\), including at the original origin's label when it is counted. Therefore
\[
    6\le f_6\le z'+7-u=z+7-r-(\tau+\epsilon)\le k-2\le6 .
\]
The penultimate inequality uses \(h+r\ge9\) if \(\tau+\epsilon=0\), and \(h+r=8\) otherwise. Thus \(f_6=6,\ k=8\); both kernel and trace reach their bounds. If \(u=7\) the trace is zero and the offseed invariant carrier from the preceding paragraph works. Otherwise the full fits \(Q_j=JX^j\) for \(0\le j\le6-u\) occur. In particular, the full offseed kernel and the fit \(J\) show that there is no unaccounted origin: if the origin is offseed silent then its axis must be the excluded one counted by \(\tau\), and if the origin is in a dead seed fibre then its clock must be a counted root of \(J\).

For any original \(\mathbf v\in F_6\), the actual ordinary weighted fit \(\mathbf b\odot\mathbf v=\mathbf s P(\mathbf c)\) has degree at most five. Indeed \(C\mathbf v\in F_7\), and both fits are in \(B_7\), of degree at most six. Their exact comparison on nine distinct seed clocks gives \(XP\) itself degree at most six. For \(Q_j\), its associated \(P_j\) vanishes at all roots of \(J\) by the original fit, including the counted origin if present. If \(u=6\), then \(P_j=0\). Otherwise write \(P_j=J S_j\), with \(\deg S_j\le5-u\). The fit \(Q_0=J\) gives \(\mathbf b/\mathbf s=S_0\) on all physical seed sites whose label is not a root of \(J\). Consequently \(S_{j+1}=XS_j\) on the same \(9-u\) labels. These differences have degree at most \(6-u<9-u\), so the identities hold as polynomials. The last \(j=6-u\) with degree cap \(5-u\) forces \(S_0=0\). In all cases every physical seed site at the \(9-u\) allowed dead labels is individually silent. No silence assertion is made about the origin fibre if it was excluded by \(\epsilon=1\).

Take \(G\) to be the span of the \(z'\) usable silent offseed axes and the uniform indicators of those \(9-u\) allowed dead seed fibres. It contains \(F_6\), and it is clock-invariant. Its dimension is \(z'+9-u=8\). The uniform indicators annihilate \(B_7\) by the actual signed pool condition, and the axes do so by actual support. All columns are individually silent and anchored at zero. Thus \(G\subset F_8\) by the same graded separation as before, and the forward obstruction applies. This completes the exclusion of \(n=9\).

## 4. Ten through fifteen labels cannot fit the physical width

For \(10\le n\le15\), all signed seed pools vanish by the scalar moments through degree fourteen. Thus the physical nonzero seed count is at least \(2n\), and there are \(k\le6\) offseed sites. The notation \(z,h,r\) from Section 3 still applies, with \(h+r\ge8\) by the same scalar quadrature argument. The original degree-six uniform trace of \(F_6\) still vanishes at all \(r\) living seed labels, and vanishes at every live offseed site. Therefore
\[
                       6\le f_6\le z+\max(0,7-r).
\]
If \(r\le6\), the upper bound is at most \(k-1\le5\). If \(r\ge7\), the uniform trace is zero and at least six silent offseed axes are needed. Consequently \(k=z=6,\ h=0,\ m=20,\ n=10\), and none of the six usable offseed axes is the literal origin. The whole \(F_6\) is their rank-six invariant span. Its outgoing gain into grade seven, with the degree-at-most-five credits in \(F_6\), gives \(f_7\ge9\). The pure growth to \(f_8=10\) forces \(f_7=9\). Also \(r\ge8\) since \(h=0\).

Every \(\mathbf v\in F_7\) has \(\mathbf s\odot\mathbf v\in E_7^\perp\) by \(2+7+7=16\). Restrict row vectors in \(E_7^\perp\) to the physical seed sites and divide each coordinate by its nonzero first-seed entry. The resulting trace space has rank at most \(26-(f_7+8)=9\). It contains the full uniform polynomial restriction of degree at most seven from \(B_8\), of rank eight on the ten numerical labels. The true \(r\) tests obtained by summing each \(\mathbf b\)-weighted trace over a living seed fibre vanish on the actual \(F_7\) traces: \(\mathbf b\odot F_7\subseteq E_8^\perp=B_7\) by \(1+7+8=16\), and the signed pools of \(B_7\) are zero. On the uniform degree-seven subspace these pooled tests have rank eight, since they are evaluations at \(r\ge8\) distinct clocks times nonzero masses. Hence the actual \(F_7\) seed restriction has rank at most one. Its offseed kernel has dimension at most six, contradicting \(f_7=9\).

This proof makes no assertion of a width-26 exclusion, nor does it give a standalone Lean theorem for the new exclusions. It leaves open the zero first seed, the one- and two-label cases, and the cases with at least sixteen first-seed labels.
