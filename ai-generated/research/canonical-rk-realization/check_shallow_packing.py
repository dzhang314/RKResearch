"""Exact integer budget regression for the shallow tall-gap tradeoff."""
from math import isqrt

def bounds(p, q):
    N = p // 8
    D = min(q // 4, N)
    T = q // 4
    J = 0
    while 8 ** (J + 1) <= D:
        J += 1
    assert 512 <= D <= N
    assert 8**J <= D < 8**(J+1)
    assert 4*N + T + D//2 <= p+1
    assert T+D//2+2 <= q
    assert 512*D <= N*N  # 64/N² ≤ 1/(8D)
    return T*(J+1)*(N//64)*(D//2+1)

if __name__ == "__main__":
    count = 0
    for p in [4096,8192,10000,65536,10**6,10**9,10**15]:
        for q in sorted({2048, p//2, p-1, max(2048,isqrt(p))}):
            if 2048 <= q < p:
                assert bounds(p,q)>0
                count += 1
    print(f"{count} finite depth and order budgets verified")
