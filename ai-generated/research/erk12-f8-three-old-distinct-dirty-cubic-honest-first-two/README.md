# The actual first-two cubic-honest gate with a dirty later old row

This is a local exact obstruction for scalar quartic rank
one in the
[three-old, eleven distinct, no-scalar-twin allocation](../erk12-f8-three-old-distinct-first-two).
The earlier old \(u\) row is Euler from origin and the
later old \(1\) row now has real **nonzero** quadratic
defect \(z\), so its \(u\)-tap is \((z+1/2)/u\).
Here \(u\ne0,1\), old mirror pairs agree internally
and negative-old and scalar endpoint columns are
silent. Actual local clocks \(s,t\) are the first
two real nonendpoint scalar receivers, both nonzero,
distinct from each other and from the two real late
old-clock mates. No ordinary order-twelve bound or
fifth condition is assumed here.

Assume all actual scalar words through cubic are honest,
so \(d=\mathcal LY-Y^2/2\) and \(\mathcal Ld\) are
scalar zero. In contrast to the honest-old case, the
two true old-only inputs are \(d,Yd\). Their values
on the earlier two nonorigin old rows are
\[
                    (-u^2/2,z),\quad(-u^3/2,z).
\]
They are independent by \(u,z,1-u\ne0\) and
vanish at the origin and all scalar nonendpoints.
The silent endpoint receiving value is not used.
The only possible two scalar quartic directions
are \(H=\mathcal L(Yd)\) and
\(E=\mathcal LY^3-Y^4/4\): all old-only through-three
comparisons are combinations of the genuine two old
values, the \(d\)-primitive is scalar zero,
and the only new pure nominal input is \(Y^3\).
Clock-prefixing any genuine through-three defect
also stays scalar zero.

At the first two genuine scalar rows \(\mathcal Ld=0\)
means that the old \(1\) tap equals \(r\) times the
older \(u\)-tap, with \(r=u^2/(2z)\).
Use the actual blended old monomial values
\(A=u+r,\ B=u^2+r,\ C=u^3+r\).
The first nonzero scalar's honest quadratic and
cubic equations give
\[
     \alpha_s A=s^2/2,\qquad
     \alpha_s B=s^3/3 .
\]
In particular \(A\ne0\), and
\(s=3 B/(2 A)=3u(2z+1)/(2(u+2z))\).
The \(u+2z=0\) case was impossible already from
the live \(A\), and \(2z+1=0\) would give the
forbidden \(s=0\). The first genuine quartic
value \(H(s)=\alpha_s(-u^2/2)(u-1)\) is nonzero.

At the second scalar \(t\), let \(\alpha_t\)
denote the older \(u\) tap and \(\beta_t\) the
actual tap into \(s\); the old \(1\) tap is
still \(r\alpha_t\), since \(d(s)=0\).
The two original pure reads now give
\[
 \alpha_t A+s\beta_t=t^2/2,\qquad
 \alpha_t B+s^2\beta_t=t^3/3 .
\]
Using \(B/A=2s/3\), the actual solution is
\(\alpha_t A=t^2(3s-2t)/(2s)\) and
\(\beta_t=t^2(t-s)/s^2\).
If true scalar quartic rank is one, then \(E/H\)
is fixed by the actual first row (where \(H\ne0\)).
The equality at \(t\) after subtracting this
actual ratio times \(H(t)\) is exactly
\[
      \alpha_t A s^2/2+\beta_t s^3-t^4/4
                         =-t^2(t-s)^2/4 .
\]
Here the \(C\)-term cancels using
\(\alpha_s A=s^2/2\), not by dividing by \(H(t)\).
It is nonzero on the actual distinctness and
nonzero clock guards. Hence the genuine scalar
quartic rank is two, even in the dirty-old
cubic-honest case. No higher condition or
existence result follows from this local gate.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy. The exact replay checks the
independent old determinant, first blend premise,
and the literal undivided second residual.
