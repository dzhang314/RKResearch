# The degenerate opening contact cannot give a finite truthful next row

This closes one singular premise in the [dependent retained-contact architecture](../erk12-f15-contact-dependent-nineteen-eleven) and records a legitimate saturation for further real searches. It treats the original first-seven bank and a single truthful next evaluation at nonzero horizon, not arbitrary degenerate openings or a new stage bound.

Put
\[
 Q(\theta)=12\theta^2-45\theta+40,\quad
 a_\theta=Q(\theta)/(15(\theta-2)^2),\quad
 q=\theta a_\theta .
\]
The normalized original first-eight variable opening and decoder have literal rational functions of \(\theta\). In opening.json of the [canonical opening](../erk11-fourteen-joint-positive-shifts), the irreducible factor \(Q\) has numerator/denominator valuations \((0,1)\) in actual row-eight columns \(1,6,7\), and the same genuine pole occurs in eleven decoder entries. The physical scaling \(s_0/\theta\) is finite and nonzero on the retained-clock premise, so this is not a removable formula denominator. Both real roots of \(Q\) are covered: the valuations are in the characteristic-zero coefficient field and its irreducible factor has discriminant \(105\).

There is also an obstruction to **replacing** the singular eighth row by arbitrary finite coefficients on the same first seven. At \(Q(\theta)=0\), the finite original stage six has the zero row. Stage seven is \(-1\) on the origin and \(+1\) on stage six, and is zero elsewhere. Both therefore have the same actual rooted profiles as the origin: the origin and stage six coincide literally as input rows, and every child read at stage seven cancels. The five original effective source rows are
\[
   (),\quad (2/3),\quad (1/4,3/4),\quad (1,-3,4),\quad (-1,6,-4,1).
\]
For a tree with children \(s\), normalize its stage vector \(\Phi_t\) by the factor \(\prod_{s}\gamma(s)\), with \(\gamma\) the ordinary tree density. Write the resulting vector as \(\Psi_t\). Let \(B_k\) denote the size-\(k\) bush and \(C_k\) the size-\(k\) chain. Direct true stage recursion gives the following two relations on each of the seven retained donors:
\[
  2\Psi_{C_2}-\tfrac{11}{3}\Psi_{B_3}+\tfrac23\Psi_{C_3}+\Psi_{B_4}=0,\qquad
  -2\Psi_{C_4}+\Psi_{[\bullet,C_3]}=0.
\]
Any one actual row truthful through size six at a horizon \(t\) must read \(\Psi_s\) as \(t^{|s|}/|s|\) for these sizes, by applying truth to each original unary parent. Thus it would force \(t^2(t-2)^2/4=0\) and \(t^4(2t-5)/10=0\). The latter is nonzero at \(t=2\); the only common real zero is \(t=0\). Hence neither of the nonzero opening horizons specified by \(Q(\theta)=0\) has a truthful finite row on those seven donors. Moving or changing earlier actual profiles is a different architecture.

For a polynomial \(F\) in either original low pull, \(F\) is divisible by \(X\). With \(b_\theta=2/\theta\), the low contact before division is
\[
 F(a_\theta)-q^3(3q^2-15q+20)F(b_\theta)/16 .
\]
The actual \(\Lambda_\theta\) divides this numerator by \(q-2\). On the guarded branch \(a_\theta\ne0,\ q\ne2\) an equivalent, saturated low equation is
\[
 \frac{\Lambda_\theta(F)}{a_\theta}
  =\frac{(F/X)(a_\theta)-\theta q^2(3q^2-15q+20)F(b_\theta)/16}{q-2}=0 .
\]
This algebra removes a spurious factor that otherwise makes both numerical low residuals vanish together at the nonphysical \(a_\theta=0\). It does not turn that excluded fibre into an allowed tableau.

## Replay

Python 3 and SymPy with RK_RESEARCH_DIR pointing to the canonical ai-generated/research.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

The script pins the original literal opening, computes the exact polynomial valuations and specialization of all finite early rows, independently recomputes the normalized original rooted stage relations on the seven actual donors, and checks the contact-numerator factor symbolically.
