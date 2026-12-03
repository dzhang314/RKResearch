# Original real DIRK14 M6 (2,2): reconstructing the remaining four heads

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual M6 double gain, \(k=z=2\), twelve head labels with live numerical \(q,bw\), sole proper formal clean \(a\) unheaded, and true escaping fourth. Work only in the residual **proper nonformal unheaded** shared clock \(\theta\) of the [remaining placements](../dirk14-m6-two-two-live-bw-escaping-twelve-head-headless-remaining-placements/README.md). The known physical front [three heads](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-first-three-heads/README.md) and tail [five inverse weighted heads](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-five-inverse-heads/README.md) supply eight distinct known labels. The other four labels have a unique monic hull determined by five fixed missing masses. The same data determine the original exterior output weights, and the shared block weights after its three remaining distinct amplitudes are chosen. This is a real necessary reconstruction, not existence of a tableau or an additional inverse grade.

## 1. Eight physical heads, not eight arbitrarily weighted coordinates

Use the [exact original live head profile](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md), [proper-root numerator](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md), and [actual grade-nine pole](../dirk14-m6-two-two-live-bw-escaping-twelve-head-headless-grade-nine-exit/README.md). Thus \(D=L_7'/56,\ f=D/(X-a)\), \(g=g'(X-\theta)\) with \(g'\ne0\); \(K\) is the actual simple twelve-head hull and \(\sigma=U/K'\) its sharp measure. The true grade-four escape satisfies \(bv=\lambda r+\gamma d\), with \(\lambda\ne0\), and its local radical compensation gives \(\mu_{bw}=\lambda\mu_q\). Thus the ordinary multiplier \(R\) of the cited numerator is the constant \(\lambda\), by comparison on at least eleven nonzero ordinary \(q\) pools. The original head mass at a label \(r\), after removing its known formal component if any, is
\[
                    -\frac{\lambda U\, g(r)^2}{f(r)K'(r)} .
 \tag{1}
\]
At each of the five missing fixed proper roots \(r\) of \(f\), all nonhead/ordinary mass contributions from the real Lobatto comparison give
\[
                    \beta_r K(r) f'(r)=\lambda U\,g(r)^2\ne0 .
 \tag{2}
\]

Both true cores are at the unheaded \(\theta\). Off it the local \(V\) is the **full raw** space. A proper nonformal head therefore has exactly one raw (its head span is one-dimensional and contains the unit). At each numeric endpoint there is the literal formal row and at most one headed row; the literal origin and terminal have head zero. The only other proper formal label \(a\) is a headless singleton. Hence each actual head has exactly one raw representative, even when its numeric label is 0 or 1. The literal front three and last five nonzero inverse-weighted heads are distinct: at least eleven of twelve actual heads have nonzero inverse clock, so taking the last five of those cannot reuse any of the first three physical heads. None of these eight labels is a root of \(f\), and \(\theta,a\) are unheaded, hence not among them. Denote their known monic hull by \(K_0\).

## 2. The remaining four labels are reconstructed by one degree-four interpolation

Let \(M_0\in\mathcal P_4\) be the unique polynomial specified on the five distinct fixed \(f\)-roots by
\[
      M_0(r)=\frac{(r-\theta)^2}{\beta_r f'(r) K_0(r)}
                      \qquad(f(r)=0).
 \tag{3}
\]
Every interpolation denominator is genuinely nonzero: \(f\) is simple, the fixed \(\beta_r>0\), and no actual head is a root of \(f\). The numerator also is nonzero by the true coprimality of \(f,g\). Write \(m_4=[X^4]M_0\). Then necessarily
\[
     m_4\ne0,\qquad
     K=K_0 M_0/m_4,\qquad
     \lambda U(g')^2=1/m_4 .
 \tag{4}
\]
Indeed the missing monic quartic \(K/K_0\) is, by (2), a scalar multiple of \(M_0\) at all five fixed roots; uniqueness and monicity yield (4). No sixth reverse head or extra SLP coordinate has been interpolated.

There is a convenient exact arithmetic form. With \(L=L_7\) shifted and \(L(1)=1\), the fixed \(\beta_r\) is \(1/(56L(r)^2)\), as follows from the original orthogonality and the fixed proper self-primitive identity of the [isolated carrier proof](../dirk14-m6-two-two-live-bw-escaping-isolated-three-raw-carrier/README.md). At a root of \(f\), the canonical differential equation gives \(D'(r)=-L(r)/(r(1-r))\). Since \(f'(r)=D'(r)/(r-a)\), (3) is the single polynomial congruence
\[
  K_0 M_0\equiv
       -56 X(1-X)(X-a)L(X)(X-\theta)^2
                       \pmod f ,
 \tag{5}
\]
with \(M_0\) chosen as remainder of degree at most four. In particular this formula does not require choosing an ordering of the five real fixed roots or assigning them to physical rows.

Necessary real conditions are now explicit: \(M_0\) has four distinct real roots, none shared with \(K_0\), \(f\), or the two unheaded proper labels \(a,\theta\). The numeric endpoints are allowed if they have not already been used as heads. If useful to a real search one can test the distinct-real-root condition without choosing roots: for the monic quartic \(M=M_0/m_4\), let \(H_{ij}\) be the power sum of order \(i+j\), \(0\le i,j\le3\), from its Newton identities. Then \(H\) is positive definite exactly when its four roots are distinct real. If they are distinct, evaluation of polynomials of degree at most three identifies the real coefficient space with the real root values and the conjugate-pair values; the trace sum of squares is positive on real roots but has both signs on each nonreal pair. For repeated roots the evaluation has a nonzero kernel, so the trace form cannot be positive definite. This is only a necessary reconstructed-hull test, not a sufficient order condition.

## 3. Original exterior and shared-block ordinary weights

Using (1) and (4), the actual single raw head weight at label \(r\) is
\[
                    -\frac{(r-\theta)^2}{m_4 f(r)K'(r)} .
 \tag{6}
\]
There is no silent zero from a numerator root because the actual head cannot be at \(\theta\). At the proper headless \(a\) the actual weight is \(\beta_a\). The literal origin and terminal each have weight \(1/56\), also when another raw at their numeric clock is a genuine head. For the origin, \(Z_0\) is its actual singleton indicator: the local \(V\) is full, there is no core, the literal row has head zero and any one other row at that clock is a nonzero headed raw, so subtracting the head projection gives exactly the literal singleton. The genuine \(P_0=D\) lift then gives \(b_1+b_s=\int D=2/56\). The terminal literal weight \(b_s=1/56\) was already original. Thus (6) is not assigned to any unheaded endpoint coordinate.

There is also a fixed total cube mass at the shared block. From the genuine grade-nine model, at every actual head \(v(r)=-f(r)/(g'(r-\theta))\). Multiply (6) by this physical head's actual \(v(r)^3\); it equals \(\lambda U f(r)^2/(g'(r-\theta)K'(r))\). No other block except the unheaded \(\theta\) can contribute to \(\mu_{bv^3}\). The actual scalar zeroth moment is zero. Divide the polynomial \(f(X)^2\) by \(X-\theta\) before evaluation: its polynomial quotient has degree nine and is annihilated by the genuine head measure. The simple-root partial fraction identity for \(1/K\) gives
\[
    \mu_{bv^3}(\{\theta\})
       =\frac{\lambda U f(\theta)^2}{g' K(\theta)}
       =\frac{f(\theta)^2}{m_4(g')^3 K(\theta)}=:\Gamma_\theta .
 \tag{7}
\]
Every denominator is actual: \(\theta\) is unheaded, \(g'\ne0\), and \(m_4\ne0\); \(f(\theta)\ne0\) follows from coprimality. The three nonzero remaining \(v_i\) on the four actual shared rows are not determined by the head labels; the first one there is literal \(v=0\). If their actual distinct values, including that zero, have monic hull \(J_v\), their four physical ordinary weights necessarily satisfy
\[
                           b_i=\Gamma_\theta/J_v'(v_i)
                            \quad(c_i=\theta).
 \tag{8}
\]
Indeed \(b|_\theta=6d/(1-\theta)^3\) in this original chart, and its true first three \(v\)-moments through degree two vanish; (7) gives the nonzero degree-three value, so the sharp four-point Vandermonde kernel gives (8). Nothing about the scalar or tree coefficients of a reconstructed \(A\) is deduced from these necessary weight expressions.

## 4. Reproduction

Both stdlib modes verify seven canonical mathematical inputs. They independently check the fixed arithmetic in (5) by exact split-place interpolation controls, and the actual residue formula (7) by separate rational polynomial/partial-fraction identities. No unknown tableau parameters are reduced to claim a real exclusion; the finite-place computations only check the fixed reconstruction operation. No sixth inverse-grade premise is used.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
