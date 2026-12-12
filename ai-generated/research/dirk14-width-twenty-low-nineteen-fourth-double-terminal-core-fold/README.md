# Terminal-core fold for the exact low fourth-double tuple

## Scope

Take an original real ordinary lower triangular width-twenty
Runge–Kutta tableau of order fourteen with genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20).
\]
Grade is rooted size minus one; \(F_j,E_j\) are the true pure
and ordinary spaces, and \(M_j=\operatorname{Ann}E_{13-j}\).
Assume the maximal clock-invariant subspace \(U\) of \(M_4\)
has dimension three. Write \(K=M_3\) (dimension two).

**Unconditional exclusion within this chart.** Suppose
\(f_5=4\), the literal terminal abscissa \(a=c_s\) is not
one, and \(K\) is supported only at the terminal numerical
clock. Then the one remaining invariant line \(U/K\) cannot
be at a different clock. The reason is an actual fold to a
nineteen-stage order-fourteen method; no comparison is made
with an array that preserves only scalar moments.

**Separate conditional scope.** If \(U/K\) is instead at
the terminal clock, this same fold excludes the \(f_5=4\)
case *when* \(q\odot g\in K\), with \(q\) generating \(M_2\)
and \(g=Ac^{\odot2}-c^{\odot3}/3\) the genuine cubic.
At \(f_5=3\) a second condition on a true grade-six square
is necessary for this argument, as made explicit below.
Neither condition is assumed for the remaining cases. No
other rank tuple or unrestricted lower bound is concluded.

## 1. The original clock trace and the automatic cubic condition

Write \(Y=I-C\) in forward indexing. All covectors in this
note are displayed as columns; the reflected causal direction
is obtained by reversing the order of these coordinates.
The [buried-weight proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands)
gives original \(D_1=0\), \(M_2\subset K\subset U\),
and \(M_4=U+\mathbb R\xi,\ M_5=U+\xi\mathcal P_1(Y),\
M_6=U+\xi\mathcal P_2(Y)\) with at least four effective
head clocks. Here
\[
       D_j=A^{\mathsf T}(Y^{j-1}b)-Y^jb/j\in M_j.
\]
In particular the local subspace at any fixed clock of
each of \(M_4,M_5,M_6\) is exactly the part of \(U\) at
that clock: a nonzero head polynomial of degree at most
two cannot vanish at the other three or more effective
labels. Comparing \(z,Yz\) in \(M_6\), respectively
in \(M_5\), by the same polynomial caps gives the exact
clock-exit kernels \(M_5\), respectively \(M_4\). Taking
annihilators gives \(E_8=E_7+CE_7\) and
\(E_9=E_8+CE_8\).

Use only the forward statements of
[the low incoming-rank proof, §§1,4](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md):
the exact shared ingress \(e_6=12,e_7=14\) pays \(C(2)\),
\(f_3=1,f_6=5,f_7=6\), the direct scalar split, the true
\(E_7=E_6+CE_6\), and noninvariance of \(F_5\) at either
\(f_5=3\) or \(4\). These are the forward initial
two-/three-detector tests, not that proof's \(e_{11}=18\)
reverse conclusions. At \(f_5=4\) the one subsequent gain
forces \(E_6=E_5+CE_5\). At \(f_5=3\) there is at most one
extra direction beyond \(E_5+CE_5\): the noninvariant
\(F_5\) supplies at least one of the two pure gains, and
the ordinary degree-six polynomials are already in the
clock span. Denote a pure grade-six representative for
this one extra direction by \(w\), or put \(w=0\) if it is
not needed. Thus at any one numerical clock, writing
\(W_j\) for the restriction of the original \(E_j\),
\[
     W_6=W_7=W_8=W_9,\qquad
     W_6=W_5 \ \ (f_5=4),\qquad
     W_6=W_5+\mathbb R\,w|_{\rm clock} \ \ (f_5=3).
\tag{1}
\]
Neither \(W_{10}=W_9\) nor an \(E_{10}\) clock-only step
is inferred.

The last ordinary weight \(b_s\) is nonzero, since an
unweighted terminal could be deleted directly, contrary
to the [unrestricted real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).
For \(\alpha=1-a\ne0\), the literal terminal read of
\(D_1=0\) gives \(A_{ss}=\alpha\), and
\(D_{2,s}=b_s\alpha^2/2\ne0\). Thus \(q=D_2\) is a true
generator of \(M_2\) with nonzero terminal entry. If \(K\)
is supported at one clock, its clock must be \(a\).
Then \(q\) and \(r=A^{\mathsf T}q-\alpha q\) are both
supported there, the latter by genuine unary advance
into \(K\). This is exactly where the main conclusion
uses \(a\ne1\). A clock-one terminal is not excluded
by this argument, absent the separate paid conditions
on \(q,r\) below.

Since \(g\in E_3\) and \(q\) kills \(E_{11}\), the
pointwise product \(q\odot g\) kills \(E_8\), so it is
in \(M_5\) and localized at \(a\). It is therefore in
the local part \(U_a\) of \(U\). If \(U/K\) is at any
other clock, \(U_a=K\) and the cubic condition
\(q\odot g\in K\) is automatic. If \(U/K\) shares the
terminal clock this last implication is not made.

Independently, \(K\) cannot be concentrated solely at
reflected clock zero. At the first proper raw weighted
row in reflected chronology, of clock \(p\ne0\), the
earlier inputs \(Yv,Y^2v\) are zero. The actual identity
there \(D_3-pD_2=p^3v/6\ne0\) puts \(p\) in the support
of \(K\). Such a row exists by the ordinary first
scalar moment. This does not supply a terminal generator
at a clock-one terminal.

## 2. What products the weight shift actually loses

For this section and the fold, it is enough to have
a generator \(q\) of \(M_2\), supported at the terminal
clock with \(q_s\ne0\), with \(r=A^{\mathsf T}q-\alpha q\)
also supported there. The surgery does not require
\(a\ne1\) once these two support conditions and the
nonzero terminal entry are paid.

We only need \(q\) to kill positive-root products
of grade up to thirteen whose factors all have grades
at most eleven. By a positive factor we mean an
actual planted factor \(A\Phi\) of grade at least one;
a grade-zero factor is just the unit. Products of grade
at most eleven are already killed by \(q\in M_2\).
For the remaining products put together any grouping
of factors into two nonempty members of the corresponding
true numerical spaces. Such products can be divided as
follows:

* A factor of grade eleven leaves degree at most two.
  By \(C(2)\) the complement is scalar and constant on
  the support of \(q\), so the product is killed.
* A factor of grade ten leaves degree at most three.
  The only nonscalar part of \(E_3\) is a multiple of
  \(g\), and \(q\odot g\in K=\operatorname{Ann}E_{10}\)
  suffices. This is the only use of that marked inclusion.
* With no factor above grade nine the product can be
  divided into factors both of grades at most nine.
  Indeed, if an individual factor has grade 4 through
  9, take that one; otherwise accumulate factors of
  grades at most 3 until at least 4, which gives at
  most 6. The rest has grade at most 9 since total grade
  is at most 13. Routine grade-\(\le11\) products were
  already dealt with. By (1), both restrictions now
  belong to \(W_6\). At \(f_5=4\) each has an actual
  \(E_5\) lift on this whole clock fibre, so their
  product is killed (grade \(5+5\)). At \(f_5=3\) the
  additional square condition
  \[
                              q^{\mathsf T}w^{\odot2}=0
  \tag{2}
  \]
  is sufficient, since \(q\) kills every \(E_5E_6\)
  product by the true \(5+6=11\) grade. Condition (2)
  is automatic when \(W_5=W_6\) on the terminal fibre,
  by replacing \(w\) there by an \(E_5\) lift. Otherwise
  it is an actual extra hypothesis, not inferred.

This proves the exact product annihilation needed under
the stated conditions. In particular there is no need
for all grade-six profiles to be constant on the support
of \(q\). The high products containing a grade-twelve
factor are explicitly repaired, rather than included in
this annihilation.

## 3. A real causal two-moment repair

Put \(\lambda=b_s/q_s\) and \(\widehat b=b-\lambda q\).
Then \(\widehat b_s=0,\ r_s=0\);
\(D_2=(\lambda\alpha^2/2)q\) from its terminal
coefficient. Using the original \(A\), the first two
defects of \(\widehat b\) are
\[
             \widehat D_1=-\lambda r,\qquad
             \widehat D_2=-\lambda\alpha r .
\tag{3}
\]
Use the leading principal array \(A_0,C_0\) of size
nineteen and restrict \(\widehat b,r\) to its rows.
These two identities survive because the omitted weight
was zero.

If \(r=0\), no correction is needed. The identity
\(q^{\mathsf T}A=\alpha q^{\mathsf T}\), the product
annihilation from §2, and the unit as the base of
root recursion imply \(q^{\mathsf T}\Phi=0\) through
grade thirteen: for a unary step use that identity,
and for a grade-thirteen product containing a grade-
twelve factor use \(q^{\mathsf T}C=a q^{\mathsf T}\).
Thus simple restriction is already order preserving.

Otherwise let \(t\) be the rightmost nonzero coordinate
of \(r\). It is at clock \(a\), strictly before \(s\).
There is a vector \(u\) in the retained physical suffix
\(i\ge t\) with
\[
           \widehat b^{\mathsf T}u=\lambda,\qquad
           (Y\widehat b)^{\mathsf T}u=\alpha\lambda.
\tag{4}
\]
Indeed a nonzero retained shifted weight at reflected
clock \(\alpha\) suffices, as do two different nonzero
shifted weighted clock labels, by solving the corresponding
two equations. If the whole suffix were shifted-unweighted,
\(\widehat D_1(t)=0\) would contradict (3). If its only
shifted weighted label were \(\theta\ne\alpha\), then
\(\widehat b_t=0\). Triangularity would give
\(\widehat D_2(t)=\theta\widehat D_1(t)\) by multiplying
each contributing term by \(\theta\). This contradicts
the ratio \(\alpha\) in (3) at the same nonzero
defect. Thus no suffix weight or span assumption has
been imposed in (4).

Set \(\widetilde A=A_0+u r^{\mathsf T}\) and use
the retained \(\widehat b\) as output weights.
This update is lower triangular and preserves the
actual retained clocks because \(r\) kills the unit.
By (3)–(4) its true \(D_1\) is zero, giving the
new exact identity
\[
                 \widehat b^{\mathsf T}\widetilde A u
                              =\alpha\lambda .
\tag{5}
\]
These are the two actual moments of the
[terminal repair](../dirk14-width-twenty-terminal-clock-local-annihilator-trim/README.md),
with the above direct proof that donors exist and the
different, weaker product verification in §2.

## 4. Full rooted order fourteen after repair

As \(r\in M_3=\operatorname{Ann}E_{10}\), all retained
rooted stage profiles through grade eleven agree by
induction. Their output loss under restriction is
\(\lambda q^{\mathsf T}\Phi=0\).
For every original grade-twelve rooted vector \(\Phi\)
the new retained vector differs from its old restriction
by exactly \(u q^{\mathsf T}\Phi\). For a unary root
this follows since its grade-eleven input is unchanged,
is killed by \(q\), and \(q^{\mathsf T}A
=r^{\mathsf T}+\alpha q^{\mathsf T}\). The rank-one
correction then has that exact value. For a nonunary
root no retained factor changes and \(q^{\mathsf T}\Phi=0\)
by §2. By (4) the scalar correction in both cases is
exactly the lost \(\lambda q^{\mathsf T}\Phi\).

At grade thirteen, a product with all individual factors
of grade at most eleven has unchanged retained factors
and zero lost output by §2. A grade-twelve factor can
only be multiplied by \(c\), the grade-one factor.
Its scalar addition is
\(\widehat b^{\mathsf T}C_0u\,q^{\mathsf T}\Phi
= a\lambda q^{\mathsf T}\Phi\) by (4); this is exactly
the lost original output at the common clock \(a\).
Finally a unary root on a grade-twelve input \(\Phi\)
has scalar addition
\[
    \lambda r^{\mathsf T}\Phi_{\rm retained}
         +\alpha\lambda q^{\mathsf T}\Phi
                =\lambda q^{\mathsf T}A\Phi
\]
by (5) and the exact grade-twelve input change. This
also agrees with the lost output. This enumerates all
rooted grades through thirteen, hence the genuinely
repaired ordinary method has order at least fourteen.
Its width is nineteen, a contradiction.

For the main \(f_5=4\) assertion both product requirements
are now paid automatically when the additional \(U/K\)
clock differs from the terminal clock. For the same-clock
\(f_5=4\) branch the result forces genuine
\(q\odot g\notin K\); in particular the actual cubic
cannot be constant on the support of \(q\). At \(f_5=3\)
the different-clock case is excluded when (2) holds
(in particular when the local sixth trace does not expand);
the same-clock case additionally needs the actual cubic
condition. The terminal-clock-one cases without a
terminal generator and all other local-core arrangements
are unaffected.

This is a source-only proof with exact parent manifests,
not a new numerical or Lean run.
