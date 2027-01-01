"""Exact verification by graded spans and order-defect ideals."""
from math import gcd


def _primitive(v):
    content = gcd(*v)
    return [a // content for a in v] if content > 1 else v


def _rational_rows(vectors, keep_witnesses=False):
    """Reduce integer vectors over Q, discarding common factors."""
    def clear(v, w, j):
        # Both pivots are nonzero. Preserve the rational span of v and w.
        d = gcd(v[j], w[j])
        a, b = w[j] // d, v[j] // d
        return _primitive([a*x-b*y for x, y in zip(v, w, strict=True)])

    def insert(basis, v):
        for j, w in basis.items():
            if v[j]:
                v = clear(v, w, j)
        if not any(v):
            return
        j = next(i for i, x in enumerate(v) if x)
        v = _primitive(v)
        for i, w in basis.items():
            if w[j]:
                basis[i] = clear(w, v, j)
        basis[j] = v
        return True

    basis = {}
    witnesses = []
    for item in vectors:
        v = item[0] if keep_witnesses else item
        if insert(basis, v) and keep_witnesses:
            witnesses.append(item)
    return witnesses if keep_witnesses else list(basis.values())


def _integer_rows(vectors, width, modulus=0):
    """Generate exactly the same row module over Z or Z/modulus.

    Euclidean quotient steps, including swapping rows, preserve the
    generated module. Reduce trailing coordinates only in the quotient.
    """
    pivots = [None]*width
    for row in vectors:
        if modulus:
            row = [x % modulus for x in row]
        for j in range(width):
            if not row[j]:
                continue
            v = pivots[j]
            if v is None:
                pivots[j] = row
                break
            # Clear the incoming pivot using unimodular Euclidean steps,
            # retaining the actual pivot coordinate, not just its content.
            while row[j]:
                q = v[j] // row[j]
                tail = [x-q*y for x,y in zip(v, row, strict=True)]
                v, row = row, [x % modulus for x in tail] if modulus else tail
            pivots[j] = v
    return [v for v in pivots if v is not None]


def _graded_bases(order, matrix, denominator, reduce_rows, normalize=lambda v:v,
                  keep_witnesses=False, counts=None):
    """The common bilinear recurrence, over the chosen coefficient ring.

    In witness mode the original vector and its tree are retained together.
    Elimination still uses primitive rational rows, but the recurrence uses
    the selected actual vectors, not the elimination rows.
    """
    def tag(row, tree):
        return (row, tree) if keep_witnesses else row

    def unpack(item):
        return item if keep_witnesses else (item, None)

    def products(n):
        if n == 1:
            yield tag([1]*(len(matrix)+1), ())
        for a in range(1, n):
            for left in rooted[a]:
                u, t = unpack(left)
                for right in branches[n-a]:
                    w, child = unpack(right)
                    if counts is not None:
                        counts[n] += 1
                    yield tag([x*y for x,y in zip(u, w, strict=True)],
                              t+(child,) if keep_witnesses else None)

    def branch(item, n):
        v, t = unpack(item)
        top = [n*sum(a*v[j] for j,a in row) for row in matrix]
        return tag(normalize(top + [denominator*v[-1]]), t)

    rooted, branches = [[]], [[]]
    for n in range(1, order+1):
        basis = reduce_rows(products(n))
        yield n,basis
        rooted.append(basis)
        # The image of a generating set generates the image module.
        branches.append([branch(v,n) for v in basis])


def tree_witness_bases(order, matrix, denominator, counts=None):
    """Exact Q grade bases, selecting actual normalized Butcher-tree rows.

    The sparse matrix rows contain (column, integer numerator) pairs
    for A with common denominator D.
    An item is (row, tree), with row exactly
    D^(n-1) * (forestFactorial(tree)*Phi_tree(A), 1).
    Each tree is a tuple of child trees in the attachment order.
    """
    if order < 1 or denominator <= 0:
        raise ValueError("require positive order and denominator")
    return _graded_bases(order, matrix, denominator,
                         lambda rows: _rational_rows(rows, True),
                         keep_witnesses=True, counts=counts)


def constraint_basis(order, matrix, denominator, counts=None):
    """At most s+1 actual tree equations determine all order-p outputs.

    Each selected row is (D^(n-1)*treeFactorial(t)*Phi_t(A), D^(n-1)).
    The equation on the physical weights is row[:-1] @ b = row[-1].
    """
    def rows():
        for n, basis in tree_witness_bases(order, matrix, denominator, counts):
            for v, t in basis:
                yield ([n*x for x in v[:-1]]+[v[-1]], t)
    return _rational_rows(rows(), True)


def _defect(n, weights, denominator, v):
    return n*sum(c*x for c,x in zip(weights, v[:-1], strict=True))-denominator*v[-1]


def verify_span(order, matrix, weights, denominator):
    """Check all grades over Q for integer-scaled DA and Db."""
    ranks = []
    for n, vectors in _graded_bases(order, matrix, denominator, _rational_rows, _primitive):
        if not vectors or any(_defect(n,weights,denominator,v) for v in vectors):
            raise ValueError(f"rooted order condition failed at grade {n}")
        ranks.append(len(vectors))
    return ranks


def defect_ideals(order, matrix, weights, denominator):
    """Integer gcds of all scaled normalized defects, one per exact grade."""
    reduce_rows = lambda rows: _integer_rows(rows,len(matrix)+1)
    return [gcd(*(_defect(n,weights,denominator,v) for v in basis))
            for n,basis in _graded_bases(order,matrix,denominator,reduce_rows)]

def defect_ideal_from_witness(order, matrix, weights, denominator, witness_numerator):
    """Grade-order gcd away from denominator primes, if witness is nonzero.

    witness_numerator must be the scaled normalized defect of one tree
    or an integer combination of such defects. It bounds the true gcd.
    """
    if order < 1 or not witness_numerator or denominator < 1:
        raise ValueError("require a positive grade and denominator and a nonzero witness numerator")
    modulus = abs(witness_numerator)
    while (common := gcd(modulus, denominator)) > 1:
        modulus //= common
    if modulus == 1:
        return 1
    reduce_rows = lambda rows: _integer_rows(rows,len(matrix)+1,modulus)
    normalize = lambda v: [x % modulus for x in v]
    for n,basis in _graded_bases(order,matrix,denominator,reduce_rows,normalize):
        if n == order:
            return gcd(modulus,*(_defect(n,weights,denominator,v) for v in basis))
    raise AssertionError("missing grade")
