#!/usr/bin/env python3
"""Independent exact replay of the literal portable Beta(1)/Beta(2) tables."""
from ast import literal_eval
from fractions import Fraction
from math import factorial
from pathlib import Path
import re


data = Path(__file__).with_name("ERK12BetaElevenGramData.lean").read_text()


def matrix(name: str) -> list[list[int]]:
    match = re.search(rf"def {name} : Array \(Array Int\) := (#\[.*?\]\])", data, re.S)
    assert match is not None, name
    ans = literal_eval(match[1].replace("#", ""))
    assert len(ans) == 5 and all(len(row) == 5 for row in ans)
    return ans


den_match = re.search(r"def den .*? then (\d+) else (\d+)", data)
assert den_match is not None
denominators = [int(n) for n in den_match.groups()]


def determinant(a: list[list[Fraction]]) -> Fraction:
    """Exact elimination. The specified Gram matrices need no row exchange."""
    copy = [row[:] for row in a]
    ans = Fraction(1)
    for i in range(len(copy)):
        pivot = copy[i][i]
        assert pivot > 0, (i, pivot)
        ans *= pivot
        for k in range(i + 1, len(copy)):
            multiple = copy[k][i] / pivot
            for j in range(i, len(copy)):
                copy[k][j] -= multiple * copy[i][j]
    return ans


for m, name, den in zip((1, 2), ("One", "Two"), denominators, strict=True):
    assert den > 0
    grid = matrix("grid" + name)
    inv = matrix("inverse" + name)
    direct = [[Fraction(factorial(i + j + 1), factorial(m + i + j + 2))
               for j in range(5)] for i in range(5)]
    assert direct == [[Fraction(x, den) for x in row] for row in grid]
    for i in range(5):
        for j in range(5):
            assert sum(inv[i][k] * grid[k][j] for k in range(5)) == den * (i == j)
            assert sum(grid[i][k] * inv[k][j] for k in range(5)) == den * (i == j)
    print(f"shift={m} denominator={den} det={determinant(direct)}")
