"""Check the finite case partition of the restored 8+12 dispatcher."""
from collections import Counter
from itertools import product

# For this census only, enumerate a harmless superset of possible support
# counts. The proof uses no geometric restrictions beyond its stated ones.
hits = Counter()
for local, off, nonzero_pool, origin_in_h, ms, first_changed in product(
    range(3), range(1, 11), (False, True), (False, True), range(12), (None, *range(12))
):
    mh = local+off
    cases = {
        "nonzero pooled off": nonzero_pool,
        "high H": not nonzero_pool and mh >= 5,
        "four H": not nonzero_pool and mh == 4,
        "three proper H": not nonzero_pool and mh == 3 and not origin_in_h,
        "three including origin H": not nonzero_pool and mh == 3 and origin_in_h,
        "two H": not nonzero_pool and mh == 2,
        "one H, at most one exterior S": not nonzero_pool and mh == 1 and ms <= 1,
        "one H, two exterior S": not nonzero_pool and mh == 1 and ms == 2,
        "one H, early y": (not nonzero_pool and mh == 1 and ms >= 3
                          and first_changed is not None and first_changed < 2),
        "one H, middle y": not nonzero_pool and mh == 1 and ms >= 3 and first_changed == 2,
        "one H, late or always flat y": (not nonzero_pool and mh == 1 and ms >= 3
                                       and (first_changed is None or first_changed >= 3)),
    }
    matching = [case for case, matched in cases.items() if matched]
    assert len(matching) == 1
    hits[matching[0]] += 1

for local in range(3):
    # No actual off H: H not zero, one old overlap, or two old overlaps.
    matching = [p for p, b in (
        ("true H zero", local == 0),
        ("one local H", local == 1),
        ("two local H", local == 2),
    ) if b]
    assert len(matching) == 1
    hits[matching[0]] += 1

assert len(hits) == 14 and sum(hits.values()) == 3+3*10*2*2*12*13
for case, n in sorted(hits.items()):
    print(f"{case}: {n}")
print("All 14 dispatcher branches are mutually exclusive and exhaustive in the finite dispatch.")
