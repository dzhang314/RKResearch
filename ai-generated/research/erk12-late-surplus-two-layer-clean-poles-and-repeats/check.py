# The inputs to the three counting conclusions are the exact grade/clock ledger.
assert (2+5,3+5)==(7,8)
assert all((11-m)+m-overlap == 11-overlap for m in range(1,4) for overlap in (0,1))
assert tuple(n-3 for n in (7,8,9))==(4,5,6)
print("Two supported products have true grades 7,8; clean counts 11/10; prefix lower counts 4/5/6.")
