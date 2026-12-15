# Equality in the even DIRK word count

This is a necessary condition, **not** a larger lower bound.
Let \(p=2q\ge12\) over a field with \(p!\ne0\), and let
\[
 r_j\coloneqq\sum_{k\ge1}\max(0,j+1-d_k),\quad
 d_1=3,\quad d_2=6,\quad d_k=2k^2+k\ (k\ge3).
\]
Suppose a lower triangular tableau of word order \(p\) attains
\(s=q+1+r_q+r_{q-1}\). Use the
[forward and reflected spaces](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations),
with \(E_j^\pm\) the physical spans, \(F_j^\pm\) the zero-model
subspaces and \(f_j^\pm=\dim F_j^\pm\).

## Both borders are necessary

The [early gains](DIRK-EARLY-GAINS.md) and the subsequent rank
steps give \(f_j^\pm\ge f_2^\pm+r_j\) for \(j=q-1,q\).
First pair \(C^\ell\mathbf1\) through \(\ell=q\) with
\(\mathbf b^{\mathsf T}\!(I-C)^a\) through \(a=q-1\).
If \(a_{11}=0\), add \(\mathbf e_1^{\mathsf T}\), which reads
the forward scalar model at zero. The pairing has rank \(q+1\):
expanding along that border and changing polynomial basis gives
the shifted Hilbert matrix \((1/(i+j+2))_{0\le i,j<q}\).
Without the border the rank is at least \(q\), but then
\(2A^2\mathbf1-C^2\mathbf1\in F_2^+\) has first entry
\(a_{11}^2\ne0\). Thus
\[
 s\ \ge\ f_q^++f_{q-1}^-+q+1-\mathbf1_{\{a_{11}\ne0\}}
    \ \ge\ q+1+r_q+r_{q-1}+f_2^- .
\]
Equality forces \(F_2^-=0\). There are no trailing zero weights:
cropping them would contradict the same bound. At the last row
the two exact reflected primitive identities therefore give
\(a_{ss}=1-c_s\) and \(a_{ss}(1-c_s)=(1-c_s)^2/2\).
Consequently \(c_s=1,\ a_{ss}=0,\ A\mathbf e_s=0\).

Now use the opposite cut: forward powers through \(q-1\), reflected
powers through \(q\), and the column \(\mathbf e_s\). It reads
a reflected model \(h\) as \(b_s h(0)\). This pairing again has
rank \(q+1\), with the same minor after reflection, so
\(s\ge f_{q-1}^++f_q^-+q+1\) forces \(F_2^+=0\).
In particular \(a_{11}=0\) and both original budgets are tight:
\[
 f_{q-1}^\pm=r_{q-1},\qquad f_q^\pm=r_q,\qquad
 E_q^\pm=(F_{q-1}^\mp)^\perp .
\]
For the last equality the border separates all \(q+1\) scalar
directions modulo the pure space. In particular
\(\mathbf e_s\in E_q^+\) and \(\mathbf e_1\in E_q^-\).
At order fourteen and width twenty these ranks are
\(f_6^+=f_6^-=5,\ f_7^+=f_7^-=7\).

## The opposite high-grade spans are full even for words

There is a stronger consequence than vanishing of the two
actual low defects. For \(2\le j\le q-1\) put
\[
 M_j^\pm\coloneqq(E_{p-1-j}^{\mp})^\perp,\qquad
 m_j^\pm\coloneqq\dim M_j^\pm .
\]
The word pairing gives \(F_j^\pm\subseteq M_j^\pm\), with
equality at \(q-1\) by the two tight cuts. The same rank gains apply to these enlarged spaces. The inclusions
\(M_j^\pm\subseteq M_{j+1}^\pm\) follow from the opposite filtration.
For \(z\in M_j^\pm\), testing an advance of \(z\) against an
opposite word of grade at most \(p-2-j\) moves the advance onto
that word. The opposite clock on the other side is its complement,
so this still has grade at most \(p-1-j\). Thus both advances carry
\(M_j^\pm\) into \(M_{j+1}^\pm\). The spaces also contain the
primitive discrepancies in \(F_j^\pm\), and the opposite scalar
powers give \(SY^i M_j^\pm=0\) for \(i+j\le p-1\). These are the
inputs to the [early interpolation](DIRK-EARLY-GAINS.md) and
[later rank steps](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption).

Counting from grade three, separately in either direction, yields
\[
 r_{q-1}=m_{q-1}\ge m_3+r_{q-1}-1,\qquad m_3\ge m_2+1 .
\]
For a cutoff at five this uses strict growth, at six the
sixth surplus, and at seven or higher the seventh surplus
followed by the individual gains. Hence \(m_2=0,\ m_3=1\).
Since \(f_3\ge1\), in fact \(M_3=F_3\). Equivalently
\[
 E_{p-3}^\pm=\mathbb F^s,\qquad
 E_{p-4}^\pm=(F_3^\mp)^\perp .
\]
For ordinary rooted order the same forward conclusions hold
for the larger rooted spans: they contain the word spans and
are still annihilated by the reflected word defects in range.

In particular at order fourteen and width twenty, **both** word
directions, and also the forward rooted direction when assumed,
have
\[
  (\dim E_6,\dim E_7,\dim E_{10},\dim E_{11})=(12,15,19,20).
\]
The case \(\dim E_{11}=19\) is therefore excluded outright, without
any assumption that a particular quadratic defect spans its
annihilator. This does not exclude width twenty itself.

## The forced profiles and one unpaid pairing

Define the shifted Jacobi polynomial by
\[
 D(x)\coloneqq
 \frac{(-1)^{q-1}}{(q-1)!\,x(1-x)}
 \frac{d^{q-1}}{dx^{q-1}}\bigl(x^q(1-x)^q\bigr).
\]
The respective scalar models of the two axes above are
\[
 H(x)=b_s(q+1)xD(x),\qquad R(y)=(q+1)yD(y).
\]
Indeed, both models vanish at zero by the literal endpoints.
Pairing through opposite grade \(q-1\) specifies their integrals
against every polynomial of degree below \(q\) as evaluation
at one times \(b_s\) and \(1\), respectively. The shifted
Hilbert matrix gives uniqueness. The displayed formulas satisfy
these equations since \(D\) is orthogonal to degrees through
\(q-2\) with weight \(x(1-x)\) and \(\int_0^1 xD(x)\,dx=1/(q+1)\).
Both identities follow by integrating by parts \(q-1\) times
in the defining formula. These are rational identities reducing
over the field using \(p!\ne0\).

Only for the next residual assume also \((p+1)!\ne0\).
Since \(D(1-x)=(-1)^{q-1}D(x)\), we obtain
\[
 \frac{\mathbf e_1^{\mathsf T}\!\mathbf e_s-
                  \int_0^1 H(x)R(1-x)\,dx}{b_s}
        =(-1)^q\frac{q(q+1)}{2q+1}.
\]
Indeed the same integrations by parts give
\(\int_0^1x(1-x)D(x)^2\,dx
=\binom{2q}{q-1}\int_0^1x^q(1-x)^q\,dx=q/((2q+1)(q+1))\).
This fixes one normalized combination of order-\((p+1)\) word
errors, not an individual error coefficient. Terms below that
order cancel by the original pairing. For \(p=14\) the result
is \(-56/15\).

## Terminal output for ordinary rooted order

Assume now the full rooted conditions. The same scalar tests and
dimension equalities apply with the forward spaces enlarged to
all rooted profiles, since they contain the word spaces and still
pair exactly with reflected words. For any pure rooted column
\(z\) of grade at most \(q-1\), the rooted product rule gives
\(\mathbf b^{\mathsf T}\!(\mathbf e_s\odot z)=0\) at total
grade at most \(q+(q-1)=p-1\). Hence \(z_s=0\).
Applied to the primitive discrepancies for every tree of order
at most \(q-1\), this says the last row, without its zero diagonal,
is itself an order-\((q-1)\) output on the first \(s-1\) stages.
At order fourteen the terminal row must therefore have order at
least six. This step uses rooted products, not merely words.

At these two cuts there is no room for additional rooted
grade-\((q-1)\) or grade-\(q\) pures. At \(q/q-1\) the
rooted numerical space is contained in
\((F_{q-1}^-)^\perp\), already filled by the word space,
so the two grade-\(q\) spaces agree. At \(q-1/q\) use
the same terminal border. All rooted grade-\((q-1)\)
pures are annihilated by the \(q+1\) independent scalar
tests on \((F_q^-)^\perp\), so their dimension is at most
\(s-f_q^--(q+1)=r_{q-1}\). It is at least this large
since it contains the word pure space. Thus at order
fourteen the forward rooted and word pure spaces agree
at grades six and seven. For example, the genuine cubic
defect \(d_3\) then has \(d_3\odot d_3\) in the word
\(F_6^+\), and \(d_3\odot F_4^+\) in the word \(F_7^+\).

In particular if \(F_q^+=F_{q-1}^++C F_{q-1}^+\), all grade-\(q\)
pures also vanish at the terminal, so the same argument extends the
terminal order to \(q\). The terminal model then has \(H(1)=1\);
since \(D(1)=q\), necessarily \(b_s=1/[q(q+1)]\).
Thus a different terminal weight forces a genuinely new direction
beyond the clock advance at the middle grade.
