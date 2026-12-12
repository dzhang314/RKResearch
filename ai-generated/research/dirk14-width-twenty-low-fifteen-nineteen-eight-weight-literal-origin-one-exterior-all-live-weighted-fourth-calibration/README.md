# The weighted fourth debut calibrates its three preceding live heads

Consider the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, one ordinarily weighted exterior singleton, and a noninvariant pure mask \(U=F_6^0\). Suppose the first physically weighted nonorigin raw is the fourth proper retained debut. As established in the [literal prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-normal/README.md), it is physical stage \(10\). Normalize its nonzero original clock \(r\) to \(1\). Let \(a,b,c\) be the three preceding distinct proper clocks and \(\delta\) its actual normalized diagonal.

* On this actual prefix, the three preceding heads are fixed up to scale by the four proper clocks and \(\delta\). A nonzero polynomial of degree at most three in \(\delta\) is necessary. The two fifth label tests also give one polynomial equation of degree at most one in \(\delta\), allowing that equation to be identically zero.
* If an exterior ghost is physically after the third proper debut, then the weighted fourth debut has \(\delta=0\) and the preceding integral Gram determinant \(\Gamma\) vanishes. After deleting its zero-output terminal row the actual grade-five rank is eight. No claim is made that such a late ghost differs numerically from a proper clock.

These statements are scoped to the physical first-weighted fourth-debut placement; no stage-bound change or exclusion of the all-live branch is inferred.

## 1. Three Hermite cardinal cuts give the head direction

Write \(J_s f=\int_0^s f(x)\,dx\), \(G=x(x-a)(x-b)(x-c)\), and \(A_i=J_1(x^iG)\), \(i=0,1,2\). The [scalar moment theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-moments/README.md) pays a nonzero ghost tap \(\kappa\alpha\) for the actual terminal output row and grade-five rank nine. In particular \((A_1-A_0,A_2-A_1)\ne(0,0)\).

For \(q\in G\mathcal P_2\), all its old non-ghost values vanish at \(0,a,b,c\). The mask cut on its ghost vector is therefore
\begin{equation}
          \kappa\,\alpha(q(\mathbf c)|_{\rm ghosts})
                    = J_1 q-\delta q(1) ,
\tag{1}
\end{equation}
using the true output scalar exactness through degree six, with the actual terminal output \(\delta\) retained. The map from \(G\mathcal P_2\) to \(\mathbb R^3\) by \(q\mapsto(J_a q,J_b q,J_c q)\) is invertible: a kernel primitive would have four distinct double roots at \(0,a,b,c\) in degree at most seven. The cut in (1) is nonzero because its values on \(G,xG,x^2G\) are \(A_i-\delta G(1)\), not all zero. For \(q\) in its kernel, the ghost vector is in \(U=F_6^0\), and after subtracting it the literal input vanishes in each of the first three proper prefixes, which have no completed pair. The compensated grade-seven discrepancy thus puts the primitive column in the plane spanned by the three live head values and their clock multiples. Both spaces have dimension two, so this image equals that plane.

For \(s\in\mathcal S\coloneqq\{a,b,c\}\), introduce
\begin{equation}
 \begin{split}
  w_s&\coloneqq\prod_{t\in\mathcal S\setminus\{s\}}(s-t),\qquad
  V_s(x)\coloneqq x^2\prod_{t\in\mathcal S\setminus\{s\}}(x-t)^2,\\
  H_s(x)&\coloneqq\frac{V_s(x)}{V_s(s)}
                    \left[1-\frac{V_s'(s)}{V_s(s)}(x-s)\right],\qquad
  K_s(x)\coloneqq\frac{(x-s)V_s(x)}{V_s(s)},\\
  \omega_s(\delta)&\coloneqq H_s(1)-\delta H_s'(1).
 \end{split}
\tag{2}
\end{equation}
Here \(H_s'\in G\mathcal P_2\) and \(J_t H_s'\) is \(1\) for \(t=s\) and \(0\) at the other two live labels. Hence \(\boldsymbol\omega(\delta)\) is exactly the normal of the identified plane, since its entries are the cut values on these cardinal inputs. It annihilates both \(\mathbf h=(h_s)_{s\in\mathcal S}\) and \((s h_s)_{s\in\mathcal S}\). No \(\omega_s(\delta)\) is zero at the actual \(\delta\): if a nonzero normal had at most two nonzero entries, those two equalities at distinct live clock values would force all its entries to vanish. Since the kernel of the two moment rows \(1,s\) on the three labels is spanned by \((1/w_s)_s\), the head can be scaled to
\begin{equation}
                              h_s=\frac{1}{w_s\omega_s(\delta)} .
\tag{3}
\end{equation}
The symbol \(\mathbf h\) in a full tableau input below denotes the same normalized genuine \(F_6\) head, with (3) as its trace here; in particular its value at the weighted fourth raw is zero.

## 2. The fourth marked column gives a nonzero cubic

Let \(I_0\coloneqq-\sum_{s\in\mathcal S}h_s K_s\) and \(p_0\coloneqq I_0'\). The degree-six polynomial \(p_0\) has \(p_0(0)=0,\ p_0(s)=-h_s\), and \(I_0(s)=0\) at all three old live clocks. Thus \(p_0(\mathbf c)+\mathbf h\) has zero non-ghost input values in all three old live prefixes.

Its ghost mask cut is also zero. Otherwise, choose \(q\in G\mathcal P_2\) with nonzero mask cut and subtract a nonzero scalar multiple of \(q(\mathbf c)\) from this input to cancel the cut. Subtract the resulting ghost vector, now in \(U\). The compensated vector vanishes on each actual old prefix, and its grade-seven discrepancy on the three live rows is that nonzero scalar multiple of \((J_s q)_s\) because \(I_0(s)=0\). But that would put \((J_s q)_s\) in the head-affine plane, contrary to its nonzero cut and the plane equality above. The ghost cut of the marked input is thus zero.

The true terminal output integrates \(p_0\) and annihilates \(\mathbf h\) (pure grade six with rooted order seven). The marked input is zero at all old non-ghost raws and only has value \(p_0(1)\) at the weighted fourth raw among non-ghosts. Hence \(I_0(1)=\delta p_0(1)\), with the true terminal factor \(\delta\). Using (3), this yields the degree-at-most-three equation
\begin{equation}
       \sum_{s\in\mathcal S}
            \frac{K_s(1)-\delta K_s'(1)}{w_s}
                      \prod_{t\in\mathcal S\setminus\{s\}}\omega_t(\delta)=0 .
\tag{4}
\end{equation}

For every actual proper quadruple in this chart, the polynomial in (4) is nonzero. The exact Wronskian identity
\begin{equation}
          H_s(1)K_s'(1)-H_s'(1)K_s(1)
                           =\left[\frac{V_s(1)}{V_s(s)}\right]^2\ne0
\tag{5}
\end{equation}
shows that a nonconstant \(\omega_s(D)\), with formal variable \(D\), gives a genuine simple pole in the rational term
\((K_s(1)-D K_s'(1))/(w_s\omega_s(D))\). If all three are nonconstant their poles cannot all coincide: a common pole would give a zero cut on all of \(G\mathcal P_2\) and hence \(A_0=A_1=A_2\). There is therefore a singleton pole in this case. If just one is nonconstant its pole survives the affine terms from the other two. If just two are nonconstant, the remaining constant-denominator term has nonzero linear growth by (5), whereas the other two are bounded at infinity. All three cannot be constant, since \(G(1)\ne0\) and \(H_s'\) form a basis of \(G\mathcal P_2\). In every case the rational sum is not zero, so neither is its cleared polynomial (4). Thus there are at most three real diagonal values for a fixed proper quadruple, before the fifth equation is used.

## 3. The fifth two scalar probes give one linear equation

Let \(e\) be the fifth distinct proper retained clock in the normalized units; it need not be a physically weighted raw. Define
\begin{equation}
         P_j(x)\coloneqq x^j G(x)(x-1)(x-e),\qquad j=0,1 .
\tag{6}
\end{equation}
Clear the full physical ghost mask of each input, which is in \(F_7\). Each compensated input has zero actual output on the first five proper prefixes: all non-ghost input labels are roots of \(P_j\), even if a pair has completed between the fourth and fifth debuts. The resulting primitive columns therefore belong on those five raws to the grade-eight band \(h\mathcal P_2(C)+\mathbb R\mathbf v\) by the [true fifth-band calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md#1-the-characteristic-zero-statements-that-will-be-specialized). In these units take \(v_s=sJ_6(rs)\); the common scale \(r\) was removed from the original profile. In particular \(v_1=J_6(r)\ne0\) by the [ordinary-profile calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md#2-the-actual-weighted-class-tap-comparison).

The head at the weighted fourth raw is zero, so for \(j=0,1\) define the corrected primitive and its interpolated quadratic value at \(e\) by
\begin{equation}
 \begin{split}
    U_{j,s}&\coloneqq v_1 J_s P_j-v_s J_1 P_j,\\
    T_j(e;D)&\coloneqq
          \sum_{s\in\mathcal S}\omega_s(D)\,U_{j,s}
                         \prod_{t\in\mathcal S\setminus\{s\}}(e-t).
 \end{split}
\tag{7}
\end{equation}
Subtracting the ordinary profile in this way gives \(U_{j,s}=h_s Q_j(s)\) for a polynomial \(Q_j\) of degree at most two on the five labels. The three known head values (3) give \(Q_j(s)=w_s\omega_s(\delta)U_{j,s}\) at \(a,b,c\); interpolation cancels \(w_s\) and gives \(Q_j(e)=T_j(e;\delta)\). Eliminating the unknown fifth head from \(U_{j,e}=h_eT_j(e;\delta)\) yields
\begin{equation}
                   U_{0,e}T_1(e;\delta)-U_{1,e}T_0(e;\delta)=0 .
\tag{8}
\end{equation}
It is linear or constant in \(\delta\), possibly identically zero. No division by the fifth head, a leading coefficient of (8), or a possible completed-pair value is used.

## 4. A physically late ghost forces the terminal diagonal to be zero

Suppose an exterior ghost at \(d\) is physically after the third proper debut. The [physical look-ahead theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-physical-lookahead/README.md) then places this unique late ghost at stage \(9\), before the weighted fourth debut. With primitive columns \(\mathbf V_i=(J_s(x^iG))_{s\in\mathcal S}\), \(i=0,1\), the same theorem gives the head direction \(L_0\mathbf V_1-L_1\mathbf V_0\) where
\begin{equation}
   B_i\coloneqq A_i-\delta G(1)\quad (i=0,1,2),\qquad
   \kappa L_i=B_{i+1}-d B_i\quad (i=0,1).
\tag{9}
\end{equation}
These identities retain the actual terminal correction at \(1\); no assumption that the clock \(d\) differs from a proper clock is needed. The transported cut has \(\boldsymbol\omega^{\mathsf T}\mathbf V_i=B_i\). Pair its normal with the head direction in (9), using \(\kappa\ne0\) and \(\boldsymbol\omega^{\mathsf T}\mathbf h=0\), to obtain
\begin{equation}
                0=B_0 B_2-B_1^2
                         =\Gamma-\delta G(1)(A_2-2A_1+A_0),
                \qquad
                \Gamma\coloneqq A_0A_2-A_1^2 .
\tag{10}
\end{equation}
The rightmost equality is an exact cancellation of the two \(\delta^2\) terms. By the literal prefix normal formula, (10) is precisely the vanishing of the terminal coordinate of the unique grade-five annihilator generator. The true first adjoint discrepancy belongs to this line and its actual terminal coefficient is \(\delta^2\). Thus \(\delta^2=0\), forcing \(\delta=0\) over the reals and then \(\Gamma=0\).

Deleting the resulting zero-output last row preserves the order-seven output. Its grade-five rank is eight, by the precise terminal-axis rank criterion of the prefix theorem at \(\delta=\Gamma=0\); no conclusion that the first adjoint discrepancy vanishes is inferred. The late-ghost branch consequently carries a separate integral Gram equation as well as the fourth cubic evaluated at zero. Neither is screened arithmetically in this packet.

## Replay

Source-only verification of the precise mathematical parents, without a finite-field sweep or Lean run.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
