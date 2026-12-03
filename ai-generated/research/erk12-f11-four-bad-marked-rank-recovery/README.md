# Actual eligible ranks from the marked physical spikes

Use the four-bad two-mode F11 attachment with the old inverse,
true size-six contrast and safe size-seven ranks and pairwise
independent responses of the
[forced-first lemma](../erk12-f11-four-bad-forced-first-row).
All eight raw clocks are distinct, avoid the five old
evaluation sites, and are individually live. Under order
twelve let \(p\) be the actual degree-at-most-two cofactor
of the first marked deviation.

**If \(p\) does not vanish at any of the four bad
old evaluation sites, the actual eligible ranks through
orders \(7,8,9,10\) are \(4,5,6,7\), respectively.**
The rank-eight/nine hypotheses of the
[tail obstruction](../erk12-f11-four-bad-order12-tail-collision)
thus follow in this chart. The proof explicitly separates
a finite off-mesh second root, a live raw second root, a
double terminal root, and the constant remaining factor.
A second root at a bad **old** site is outside the claim.
This is not a new global real stage-count bound.

## 1. Common original mark and terminal spike

Write \(K_5=XL\), where \(L\) is the monic polynomial of the
four bad old sites, and \(N\) for the degree-eight raw
nodal polynomial. The canonical first actual row gives
live terminal clock 1, and the marked deviation
\(d=\lambda TB-\lambda T^2/2\) has nonzero
\(p\in P_2\), \(p(1)=0\), by the actual penultimate
donor. Rescale \(p,d\) together for these arguments so
\(p\) is monic. Write \(G(c_i)=\lambda_i K_5(c_i)N'(c_i)\).
This is nonzero even at a possible marked cofactor root
which happens to be a live raw node.

Exactly as in the forced-first proof, the actual pure
six moments give \(P_\alpha\in P_5\) for each of the
two real actuator modes \(\alpha\), with
\[
 L(c_i)\lambda_i N'(c_i)U_i^\alpha=P_\alpha(c_i),\qquad
 P_\alpha(s)=-b_s\mu_s^\alpha L'(s)N(s).
\]
Interpolate \(Q_\alpha(c_i)=p(c_i)P_\alpha(c_i)/G(c_i)\).
The actual paired marks through degree three let one
test by the cubic cardinal of each bad site separately,
giving
\(Q_\alpha(s)=-p(s)\mu_s^\alpha/s\) and
\(\int\ell_s Q_\alpha=0\).
Here \(Q_\alpha\in P_7\) by interpolation, the largest
test degree in the scalar rule is \(4+7=11\),
and there is no additional \(L\)-test assumed at cost two.
Thus
\[
 Q_\alpha=(X-1)R_\alpha,\qquad
 R_\alpha\in V=\operatorname{span}(J_4,J_5,J_6),
\]
where **throughout this packet** the monic \(J_j\)
have positive weight \(w=X(1-X)\) on \([0,1]\).
The terminal root follows from \(p(1)=0\) at its live
raw node. The character of \(V\) follows by
\(R_\alpha\perp w P_3\). The original two mode columns
are independent here: their evaluations at any two
bad sites have an invertible actual \(\mu_s\) matrix
and \(p(s)\ne0\).

Use the exact degree-eleven scalar rule parameter
\(\xi\) and define the polynomial divided integrals
\[
 A_N(Y)=\int_0^1 K_5(X)\frac{N(X)-N(Y)}{X-Y}\,dX+\xi,\qquad
 A_Q(Y)=\int_0^1 K_5(X)\frac{Q(X)-Q(Y)}{X-Y}\,dX .
\]
At raw sites \(A_N(c_i)=G(c_i)\).
Then the standalone Bezout relation for each original
mode is
\[
                         QA_N-NA_Q=pP .                 \tag{1}
\]
Both polynomials have degree at most seven and agree
on all eight raw sites.

All cases below have a genuine linear mode combination
\(Q_*=pJ_5\). Here is a useful common identity for its
actual numerator \(P_*\). Set \(I_*=\int_0^1 X J_5\).
For any \(f\in P_5\),
\(\int X f J_5=f(1)I_*\) by division by \(1-X\) and
the actual weight \(X(1-X)\) orthogonality. In particular
\(J_5(1)I_*=\int XJ_5^2>0\), so \(I_*\ne0\).
For \(p(1)=0,\deg p\le2\), split the divided
polynomial for \(pJ_5\) to obtain
\[
          A_{pJ_5}=p A_{J_5}
                  +\frac{p}{Y-1} L(1) I_* .
\]
Indeed the extra divided factor of \(p\) has degree at
most one in \(X\), so the just-proved identity applies
after multiplying by \(L\). Dividing (1) as polynomial
identities now gives
\[
     P_*=J_5 A_N-N A_{J_5}
                            -\frac{N}{Y-1} L(1)I_* .
\]
It follows **at all raw nodes** that
\[
      P_*(c_i)=G(c_i)J_5(c_i)\quad(i\ne{\rm terminal}),\qquad
      P_*(1)-G(1)J_5(1)=-N'(1)L(1)I_*\ne0 .              \tag{2}
\]
This paid terminal spike is independent of whether a
second cofactor root is raw, off-mesh, or repeated
at the terminal. It does not divide by \(p(c_i)\).

## 2. Earning the aligned mode in each actual branch

### Finite second root not raw and not bad

Let \(p=(X-1)(X-z)\), \(z\ne1\), \(N(z)L(z)\ne0\);
the old truthful origin is allowed here.
Some nonzero original combination \(Q_0=(X-1)(X-z)S\)
vanishes at \(z\). Evaluating (1) there gives
\(\int_0^1 w L S=0\).
Also \(R_0=(X-z)S\perp wP_3\). Dividing \(L-L(z)\)
by \(X-z\) gives a cubic, so \(\int w S=0\).
The four subsequent moments follow recursively from the
orthogonality of \((X-z)S\). Thus \(S\) is a nonzero
multiple of \(J_5\), and normalize to \(Q_*=pJ_5\).
The other independent \(Q\) cannot vanish at \(z\):
otherwise its quotient would be proportional to \(J_5\)
by the same reasoning.

### Finite second root is a live nonterminal raw clock

Now \(N(z)=0\), \(z\ne1\), and \(L(z)\ne0\).
Both \(Q_\alpha(z)=0\) by the original interpolation
with \(G(z)\ne0\); do **not** divide by \(p\) there.
The corresponding \(S_\alpha=Q_\alpha/p\) span
\(\{S\in P_5:S\perp w(X-z)P_3\}\).
Its dimension is two because the dual map on \(P_3\)
is injective: test \((X-z)f\) against \(f\) using the
positive weight \(w(X-z)^2\).
This space contains \(J_5\). For an independent other
\(S\) it has \(\int w S\ne0\), else the same recurrence
would force \(S\) into \(J_5\).
Differentiate the actual (1) at the raw \(z\).
Since both \(N,Q\) vanish there and \(p'(z)=z-1\),
\[
 P(z)-G(z)S(z)
     =\frac{N'(z)L(z)}{z-1}\int w S .                    \tag{3}
\]
Indeed \(A_Q(z)=\int K_5(X)(X-1)S=-\int w L S
=-L(z)\int w S\).
Equation (3) is an original live-node numerator
mismatch, not a quotient \(Q(z)/p(z)\).

### Double root at the physical terminal

Now \(p=(X-1)^2\).
In the two-dimensional \(R\) span choose a nonzero
\(R_0\) with \(R_0(1)=0\), so \(R_0=(X-1)S\).
Differentiating (1) at 1 gives
\[
       0=R_0(1) G(1)-N'(1)\int K_5 R_0 .
\]
The integral is \(-\int w L S\); subtract \(L(1)\)
as before, obtain \(\int w S=0\), and recur to conclude
\(S\) proportional to \(J_5\).
The actual aligned mode follows. The other independent
mode \(R\) must satisfy \(R(1)\ne0\), or the same
argument would make it proportional.
The terminal spike (2) has already been earned by
an exact polynomial identity, not by a simple-root
assumption.

### The remaining factor is constant

Now \(p=X-1\). The degree-seven coefficient in (1)
must vanish, since \(pP\) has degree at most six.
For \(Q=(X-1)R\) it is
\[
       -\langle R,J_4\rangle_w+\xi[X^6]R .
\]
Indeed the divided coefficient is \(\int K_5Q=-\int w L R\);
\(L\) is monic degree four and \(R\perp wP_3\).
The displayed functional is nonzero on \(J_4\).
Its kernel in the three-dimensional \(V\) has dimension
two, contains \(J_5\), and equals the two actual modes'
\(R\) span. The other independent \(R\) has nonzero
sixth coefficient: a degree-at-most-five vector in the
kernel is proportional to \(J_5\).
This gives the aligned mode again, while retaining
the necessary nonzero leading term for the other mode.

## 3. Literal rank recovery

Let \(v\) annihilate the actual eligible cumulative
sources through size \(n\), \(7\le n\le10\).
The genuine safe \(K_5P_{n-6}\) test gives a numerator
\(r\in P_{12-n}\) for \(v_i=r(c_i)/(K_5(c_i)N'(c_i))\).
For any actual mode its original zero-mark pairing uses
\[
 \sum_{i\ {\rm raw}}\frac{r(c_i)P_\alpha(c_i)}
                           {L(c_i)G(c_i)N'(c_i)}
                       +\sum_{s\ {\rm bad}}
                          \frac{r(s)Q_\alpha(s)}
                               {p(s)L'(s)N(s)} .        \tag{4}
\]
This follows by the exact raw actuator and old cardinal
interpolation. In particular division by \(p(s)\) is
only at old bad sites, paid by the stated guard.
For nonzero marks multiply the two types of summands
by the same clock power.

For the aligned mode the expression (4) is exactly the
twelve-site leading cardinal sum of \(rJ_5\), plus the
terminal difference in (2). Its degree is at most ten,
so the cardinal sum is zero. By (2) the mark therefore
forces \(r(1)=0\).

With a genuine quadratic \(p\), subtract the already
paid \(d\) times a polynomial of degree at most \(10-n\)
to leave a multiple of \(r=X-1\).
This subtraction stays in the actual annihilator:
the original paid \(d\) tests support the corresponding
leaf-mark budget (or multiply their safe and paired
vectors by the same polynomial, using
\((X^j-s^j)\ell_s\in K_5P_{j-1}\)).
If a nonzero leftover existed, its zero-mark test
against the other physical mode would be as follows.
* **Finite off raw:** (4) is the full raw-plus-bad
  cardinal sum of \(Q/(X-z)\), equal to
  \(-Q(z)/(L(z)N(z))\ne0\).
* **Live raw second root:** (4) is the zero cardinal
  sum of \((X-1)S\), plus (3) at the genuine raw
  root. Its exact mismatch is \(\int w S/G(z)\ne0\).
* **Double terminal:** (4) is the cardinal sum of
  \(R=Q/(X-1)\) with the terminal term omitted
  (the raw \(v\) component is zero there).
  The full sum is zero and the omitted term is
  \(R(1)/(L(1)N'(1))\ne0\).

If \(p=X-1\), we can likewise subtract every paid
polynomial of degree at most \(10-n\) after the
terminal constraint, leaving a multiple of
\(r=(X-1)X^{11-n}\).
Test the highest actual mark \(m=n-7\) against the
other mode \(R\). The terminal \(r\) is zero, and
the pairing is the cardinal sum of \(X^m rR\).
This has degree eleven, with nonzero leading
coefficient \([X^6]R\). Hence the pairing is nonzero.
No finite-root argument was used in this branch.

Thus in all four cases the literal eligible annihilator
is exactly \(dP_{10-n}\), with independent nonterminal
evaluations as in the tail proof. This gives the claimed
ranks and applies the already certified tail contradiction.
Ranks are earned from true scalar and paired physical
reads, not inferred from numerical ratios or a generic
rank of the head.

## Replay

Use Python 3 and SymPy. The script pins the two scoped
prerequisites, verifies the positive Jacobi weight
distinction and exact terminal identity symbolically,
and independently checks the live-raw and double-root
spike signs and the highest-mark cardinal degree.
Nothing in the replay treats a near-zero rank as exact.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
