# Moving weighted-origin DIRK14: raw 14 exclusion and the later-axis corollary

**Exact scope.** Keep the [original moving weighted literal-origin
chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-explicit/README.md): real ordinary
DIRK order fourteen at width twenty with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), zero maximal
reverse invariant core, \(f_5=3\), and strict regular cyclic
support \(R\) with hidden cubic. The three actual weighted
exterior cleans \(O,a,t\) have clocks \(0,a,t\), distinct and
in physical order, and their moving non-Gauss parameter
\(\lambda\ne0\). The fourth exterior raw is the actual pure
axis \(s\). We exclude a second proper clean \(t\) at
**physical raw 14**, and separately give a corollary for raws
15–20. No numerical ordering of the clocks is assumed.

## 1. The exact original grade-eight trace and prefix rank

The [regular trace](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md) gives
\(M_6=\operatorname{Ann}E_7=\xi\mathcal P_5(C)\) supported on \(R\).
Thus \(e_O,e_s,e_a,e_t\) are individually in \(E_7\),
by double annihilation. Write \(m\) as the original affine
coefficient, nonzero on the sixteen distinct cyclic clocks.
The \(E_6\) trace on \(R\) is \(\mathcal P_8/m^2\).
Taking its clock step gives \(\mathcal P_9/m^2\) in \(E_7|_R\),
with equality from the degree-seven scalar model and
\(F_7=\mathbb R e_s+W\mathcal P_4(C)\), \(W|_R=G/m^2\),
\(\deg G=5\). Similarly \(E_7\) and its clock step give
\(\mathcal P_{10}/m^2\) in \(E_8|_R\).
Its dimension is eleven by the distinct \(R\) labels; since
\(e_8-e_7=1\), the trace cannot grow by more than one.
Therefore \(E_8|_R=\mathcal P_{10}/m^2\).

For raw \(t=14\), the inclusive prefix contains ten distinct
\(R\) clocks, and the four actual exterior raws. Interpolate
arbitrarily on those ten \(R\) rows in the grade-eight
trace and then use the four genuine exterior axes to
adjust their values independently. This is a full
rank-14 prefix crop, even if an exterior shares a clock
with an \(R\) row. Inclusion gives the same rank for \(E_9\).
The global ranks \(e_8=15,e_9=16\) give prefix-zero
kernel dimensions one and two, respectively.

Choose a nonzero \(f\in E_8\) vanishing through \(t\).
Its trace is proportional to \(D_{10}/m^2\), where
\(D_{10}\) is the monic hull of the ten earlier cyclic clocks:
the degree-at-most-ten numerator has those ten roots and
cannot vanish identically, since all exterior coordinates of
\(f\) are zero. Thus \(f\) is nonzero at every one of the six
distinct later \(R\) clocks. It follows that \(f,Cf\) are
independent and span the \(E_9\) prefix-zero kernel.
By original triangularity \(Af\) is in this kernel.
Also \(Ae_t-\delta e_t\), \(\delta=A_{t,t}\), is in the
\(E_8\) prefix-zero kernel: the original column \(t\) is zero
above \(t\) and its entry at \(t\) is precisely \(\delta\).
Consequently
\[
                 Af=\ell(C)f,\qquad Ae_t-\delta e_t=\gamma f
\tag{1}
\]
for a real affine \(\ell\) and a real **constant** \(\gamma\).
These are entire original vector equalities, including all
later entries.

## 2. Raw 14: the unequal pairing budgets suffice

Choose any genuine scalar model \(p\) of \(f\) in grade eight,
and a scalar model \(p_t\) of \(e_t\) in grade seven.
No uniqueness of \(p\) is required: once chosen, its clock
and primitive models in grade nine are \(Xp\) and \(Jp\),
where \(Jp(x)=\int_0^x p\). By (1), the scalar difference
\(Jp-\ell p\) evaluated on the clocks is pure of grade at
most nine, and \(Jp_t-\delta p_t-\gamma p\) is pure of
grade at most eight. Order fourteen pairs these pure
differences with scalar tests of degrees at most four
and five, respectively, by \(9+4=13\) and \(8+5=13\).
For the second read, the genuine grade-seven axis gives
\(\int_0^1 p_t r=b_t r(t)\) for \(\deg r\le6\).
Put \(J^*q(X)=\int_X^1 q\). Polynomial Fubini,
with \(\deg J^*q\le6\) in the axis test, yields
\[
 \begin{aligned}
   \int_0^1 p(J^*q-\ell q)&=0 &&(\deg q\le4),\\
   \gamma\int_0^1 p q
        &=b_t\left(\int_t^1 q-\delta q(t)\right)
                                      &&(\deg q\le5).
 \end{aligned}
\tag{2}
\]
There is no claim that a pure grade-eight or grade-nine
field locally vanishes at a clean.

Suppose \(\delta\ne0\). The
[universal clean-block reverse identity](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-clean-block-reverse-read/README.md#1-the-genuine-grade-thirteen-reverse-port)
gives \(\delta=R_G(t)/G(t)\) with \(R_G(t)=\int_t^1G\) and
\(G(t)\ne0\); hence \(h=1-t\ne0\).
If \(\gamma=0\), the second read at \(q=X-t\)
contradicts \(b_t h^2/2\ne0\).
Otherwise for any \(q\in\mathcal P_4\), the second
read applies to \(J^*q-\ell q\) since its degree is at
most five. Its left side is zero by the first read.
Using \(b_t\ne0\) and integration by parts gives
\[
   \int_t^1 S(X)q(X)\,dX+\delta\,\ell(t)q(t)=0,\qquad
              S(X)=X-t-\delta-\ell(X).
\]
Take \(q=(X-t)S(X)\), of degree at most two. The point
term is zero and the integral becomes
\(h^2\int_0^1 u S(t+h u)^2\,du\), forcing \(S=0\).
Then \(q=1\) gives \(\delta\ell(t)=-\delta^2=0\).
This excludes an implicit raw 14 with either value of
\(\gamma\). The argument is valid also if \(t>1\),
by the oriented substitution just displayed.

## 3. Separate later-axis corollary: raws 15–20

If \(t\) is any physical raw at least 15, its inclusive
prefix includes all four exterior raws and at least
eleven distinct cyclic clocks. Hence the \(E_8\) restriction
to that prefix is **injective**: a through-zero field
has rational cyclic numerator of degree at most ten
vanishing on at least eleven distinct labels; it therefore
vanishes on all \(R\) and on the four exterior raws.
As before, \(Ae_t-\delta e_t\in E_8\) vanishes through the
prefix by original causality, so it is identically zero.
The grade-eight protected axis pairing used in the second
line of (2), now without any \(f\), gives
\(\int_t^1q=\delta q(t)\) for \(\deg q\le5\).
Taking \(q=X-t\) forces \(t=1\), and \(q=1\) then
gives \(\delta=0\). This argument uses no newer rank of
a restricted stage space other than the stated injectivity.

## 4. The same scalar graph excludes each resulting explicit row

In each placement just considered we have proved
\(\delta=0\), so the universal reverse identity forces
\(R_G(t)=0\). The [observed unit gcd](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-reverse-gcd/receipt.json)
tests precisely \(S(a,t)=60 L_7(a)R_G(t)\) on the unchanged
degree-60 first-clock block and linear second-clock graph
with 18 real ordered pairs, by its
[pinned numerator identity](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-reverse-gcd/README.md#exact-numerator-with-no-new-clock-denominators).
Here \(L_7(a)\ne0\). This verified arithmetic unit uses
no physical placement and excludes the required zero.
We do not transfer any earlier placement theorem.
This source-only argument excludes raw 14 and,
by the separately proved corollary, raws 15–20 in the
stated chart.

## 5. Exact all-placement dispatch in this moving chart

In the [moving literal-origin ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-finite-mask-projection/README.md),
\(O\) is literally first and the other two weighted cleans
are the distinct proper \(a,t\) in physical order. The
[actual tied-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
forces \(a\) to be raw 8 without further restrictions on
the second clean. Thus every \(t\) is precisely one of
raws 9 through 20. The scopes in the following dispatch
use the same original tableau and the same moving scalar
profiles:

| Physical raw of \(t\) | Exclusion |
| --- | --- |
| 9–11 | The [early diagonal theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-explicit/README.md) forces explicitness, then the [observed unit gcd](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-reverse-gcd/receipt.json) excludes the scalar condition. |
| 12 | The [original raw-12 proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-second-clean-raw-twelve-exclusion/README.md). |
| 13 | The [original raw-13 proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-second-clean-raw-thirteen-exclusion/README.md). |
| 14 | §§1–2 and the universal scalar unit in §4. |
| 15–20 | The independently proved later-axis corollary, §§3–4. |

Thus this exact strict regular moving non-Gauss weighted
literal-origin allocation is excluded. This is not a
dispatch of all \(f_5=3\), any other rank tuple or support,
or unrestricted order-fourteen DIRK. There is no new replay
or calculation in this dispatch.
