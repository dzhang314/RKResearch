"""Direct exact next-order failure, independent of the general tree enumerator."""
from math import factorial
from base import flat, zero
from readback import load
from tower import F, q


def main():
    blocks, N, b = load()
    one, nil = F(1), F(0)
    gamma = one / (7*q+2)
    v = flat([c.scalar(one) for c in blocks])
    out = flat([c.dual(w) for c, w in zip(blocks, b)])
    for p in range(1, 11):
        residual = factorial(p) * sum((a*x for a, x in zip(out, v)), nil) - one
        assert zero(residual) == (p < 10), p
        if p < 10:
            v = [gamma * (v[i] + sum((a*x for a, x in zip(row, v)
                                      if not zero(a) and not zero(x)), nil))
                 for i, row in enumerate(N)]
    print("The first nine chain conditions vanish; the order-ten chain fails exactly.")


if __name__ == "__main__":
    main()
