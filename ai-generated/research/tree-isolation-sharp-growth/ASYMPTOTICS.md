# Precise asymptotics of isolated-defect width

Written proof using Otter asymptotics, not Lean. Exact finite computational illustration in knapsack.py.


David's recent question emphasized constants hidden by asymptotic notation. The previous two runs established a worst-case isolated single-tree response width exp(Theta(n/log n)). The asymptotic constant is now determined, including the next log-log correction. This is a separate expressivity theorem, not the ordinary order-p minimum stage count.

Let W(n) be the largest, over n-vertex rooted unordered trees T, of the least standalone RK stage count that realizes the elementary-weight vector delta_T on all trees through grade n. Fix any common diagonal gamma (including zero), and any nonzero coefficient ring in which (n-1)! is a unit. Then, with natural logarithms,
log W(n) = (log 2)(log alpha) n/(log n + (1/2) log log n) + O(n/(log n)^2),
where alpha=2.955765285651995... is Otter's rooted-tree exponential growth constant. Thus the leading coefficient is 0.7512035229405324. Both this coefficient and the coefficient -1/2 of its relative log-log correction are exact. The bounds are uniform over these rings and fixed diagonals. For ERK and DIRK the same statement holds for least combined stages of two order-at-least-(n-1) tableaux differing only on T by a unit: append the correction to an ordinary-order method, whose O(n^(3/2)) stages are negligible. For strict SDIRK this corollary requires a separate sufficiently economical ordinary-order construction at the prescribed diagonal; the standalone width result itself is unconditional.

Proof: Let a_j count rooted unordered trees of size j. Otter's classical formula states a_j~c alpha^j j^(-3/2), c>0. Sources: [Otter 1948](https://doi.org/10.2307/1969046), [rooted vs unrooted constants explicitly](https://math.unideb.hu/sites/default/files/upload_documents/numbertree.pdf#page=2). The prior two checkpoints prove that W(n) lies between Q(n) and n Q(n), where
Q(n)=max product_U(m_U+1), over nonnegative integer multiplicities of rooted branch types with sum_U |U|m_U=n-1.
Indeed Q(n) is the maximum of P(T), the root multiplicity product. The maximum over subtrees of size <=n agrees with this maximum for exact size n because any smaller tree can be extended by adding leaf children without decreasing P. The prior construction and rank bound sandwich W(n). It is therefore enough to estimate log Q(n) up to O(n/log² n).

Set r=(log n + (1/2)log log n)/log alpha and lambda=(log 2)/r. For each type of size j write log(m+1)=sum_{k=1}^m log(1+1/k). A Lagrangian upper bound for any multiset is
log Q(n) <= lambda(n-1) + sum_j a_j sum_{k>=1} max(0,log(1+1/k)-lambda j).
This follows simply by bounding each marginal term after subtracting the cost lambda j.

For k=1, only j<r contributes; the total is (log 2)/r times sum_{j<r} a_j(r-j). That sum is O(alpha^r r^(-3/2)): split at r/2, use the Otter upper bound and sum the convergent geometric tail of distance from r, while j<r/2 is exponentially smaller. Since alpha^r=n sqrt(log n), the first-increment surplus is O(n/log² n).

For k>=2, positive surplus requires j<eta r, eta=log(3/2)/log 2<1. Also log(1+1/k)<=1/k, so positivity requires k<1/(lambda j)<=r/log 2. Each surplus is at most log 2, giving total O(r sum_{j<=eta r} a_j)=O(r alpha^(eta r))=o(n/log² n). Hence log Q(n)<=n log 2/r + O(n/log² n).

For the lower bound choose an integer j=ceil(r+C) for a sufficiently large fixed C. Otter's estimate gives a_j j/n asymptotically bounded below by a positive constant times alpha^C, so C can ensure a_j>=floor((n-1)/j). Take that many distinct size-j children, and fill any leftover vertices with leaves. Every such child contributes log 2 to log P(T), giving log Q(n)>=floor((n-1)/j) log 2 = n log 2/r + O(n/log² n). The factor n in the stage-width sandwich contributes only log n and is negligible. This establishes the formula. The proof invokes Otter asymptotics rather than a Lean or finite numerical certificate.

### Exact finite computation of the combinatorial width bounds

For the same Q(n), a simple exact integer dynamic program avoids enumerating trees. For a fixed child size j and total k child occurrences among a_j types, write k=q a_j+r (0<=r<a_j). The product is maximized by balanced multiplicities q or q+1, giving gain (q+1)^(a_j-r)(q+2)^r. The balancing proof moves one occurrence from a multiplicity x>=y+2 to y: x(y+2)>(x+1)(y+1). Grouped unbounded knapsack over j with budget n-1, maximizing the product of these gains, computes exact Q(n). Empty groups have gain 1.

I replayed this with BigInt through n=200, generating a_j by Otter's recurrence. For n=1,...,21, Q(n)=1,2,3,4,6,8,10,12,16,20,24,32,40,48,60,72,84,96,120,144,168. Q(50)=14336; Q(100)=10616832; Q(200)=1082331758592. These are exact lower bounds for worst-case standalone isolated defect width, not minimum ordinary stages. The upper bound nQ(n) remains valid. For two tableaux sharing A, Q(n) bounds the shared stage count; for independent A it bounds combined count.
