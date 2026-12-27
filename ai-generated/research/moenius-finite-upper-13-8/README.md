# Uniform finite upper coefficient 13/8

**Result.** For every positive order p and every nonzero commutative
unital ring in which p! is a unit there exists an explicit tableau of
order at least p with at most (13/8)p^(3/2) stages. This improves the
previous uniform 5/3 bound; the leading asymptotic coefficient 4/3
is unchanged. The proof uses Moenius's local-block, joining and endpoint
lemmas, the [degree reduction](../moenius-finite-upper-refinement/README.md)
and [localization](../moenius-localized-upper/README.md). It is not
a Lean formalization.

For a lift k -> n with W=n-k-1 >= 0, split W into positive widths
whose sum is W. Each local block of width w and a anchors has cost

    c(n,w,a) = aw+w(w-1)/2+(2a+w-1)floor(m/2)+a(m mod 2),
    m = floor((n-1+w)/a).

The lift costs n plus the sum of these costs, provided n <= 2k+2.
The circuit can use a pool of 2a+w-1 sites per block, so require the
total pool size <= 2n. At endpoint order p the two lifts target
orders floor(p/2) and p-floor(p/2)-1; hence the p-node rational grid
in the localization argument suffices. All other denominators
are <= p by the same degree reduction. In particular these are
constructive bounds over factorial-invertible rings.

The finite recurrence in check.py minimizes over candidate
previous orders and joined blocks, with a width-one lift always
available. For n <= 400 use min-plus convolution of independently
optimized individual blocks (up to six), retaining the site count
of the chosen minimizer and accepting only admissible schedules.
For larger n use at most twelve nearly equal blocks, choosing
the total width from the seven integer multiples of B floor(sqrt(2n))
listed in the code; the same site and nonlinear remainder checks
apply. It is not necessary to find an optimal schedule. The integer
comparison 64 count(p)^2 <= 169 p^3 is checked for p <= 60000,
where count is the smaller of the endpoint schedule and Euler
extrapolation.

For the infinite tail take k=10j^2, n=10(j+1)^2 with j>=54.
Allocate W=20j+9 across four blocks, widths at most 5j+3
and a=2(j+1). Then m<=5j+7, and

    c <= (2j+2)(5j+3)+(5j+3)(5j+2)/2+(9j+6)(5j+7)/2
      = 45j^2+75j+30.

Thus the lift including forcing calls costs <=190j^2+320j+130.
The site budget is at most 4(4j+3)+20j+9=36j+21 <= 2k;
the nonlinear remainder condition is automatic. A partial lift
uses at most four blocks, each no wider than the full lift,
and no bigger target degree, so satisfies the same bound and
localization tests. In particular W=0 needs no blocks.

Set U(m)=(190/3)m^3+65m^2+(5/3)m. Then U(j+1)-U(j) equals
the displayed lift cost. The checked finite program supplies
D(10*54^2)<=U(54). Hence any target n>=10*54^2 costs at most
U(ceil(sqrt(n/10))). For p>=60000 let t=sqrt(p/20)>=54,
r=55/54 and m=ceil(t)<=rt. Both endpoint programs are bounded
by U(m), so

    (p+2U(m))/t^3 <= (380/3)r^3+(20+130r^2)/54+(10/3)r/54^2
                  < (13/8)20^(3/2).

The last strict inequality is verified by exact squaring in the
same script. This proves the stated uniform finite bound without
claiming an improvement to the leading asymptotic coefficient.
