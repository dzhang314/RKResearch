from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parents[1]
prefix="dirk14-degree-eight-five-measured-"
pins={
    "dirk14-degree-eight-seven-new-filter-transfer":"754250dbd64b33beeaa3ed61bdd2414884d0cb113e377ea19f4d0742e1ccd2ec",
    "dirk14-degree-eight-three-distinct-repeat-cap":"2a35f436c86b04431abf93737c42ede548f27c8be12b3bea5b3173aa052b51f2",
    prefix+"supported-old":"7997a82e1a19346c794be44d6ca98ef4255880709f08acfe70a9b6ac8e7c100d",
    prefix+"no-origin-single-repeat-cap":"fbcca2f5fc6defe84f614998219170ad5beb837319e34803d92d9e561d308ee4",
    prefix+"single-repeat-origin-cap":"8383f75486d3e65a0254311f6afe2981808f641eb98dbc05a878d98cdbe5e225",
    prefix+"two-proper-repeat-chronology":"413ce400fdbc53b4cc6a546526a50b8a1a4ce4be6da958787be4b574f8dd01dd",
    prefix+"two-repeat-scalar-resultant":"c9f4d0f6352bf0fb056ef729dcf597a6dd76ce0a5516dd23610285485876356d",
    prefix+"disjoint-triple-cap":"600304162f411f4f3dfb0b81cc96488a17ce8b7cf359fb35ad5b921d5f777bcf",
    prefix+"disjoint-proper-origin-pairs-cap":"42c32b9263a375ea22df02e0e4403bc82f6b5a508ef3fa69d2ff414fe9ab1abe",
}
for d,pin in pins.items():
    here=base/d
    p=here/"SHA256SUMS"
    assert sha256(p.read_bytes()).hexdigest()==pin
    for line in p.read_text().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((here/f).read_bytes()).hexdigest()==h
    o=StringIO()
    with redirect_stdout(o):
        run_path(str(here/"replay.py"))
    assert o.getvalue()==(here/"expected.txt").read_text()
def parts(n,m):
    if n==0:
        yield ()
    else:
        for k in range(1,min(n,m)+1):
            for L in parts(n-k,k):
                yield (k,)+L
P=list(parts(7,7))
assert Counter(map(len,P))=={1:1,2:3,3:4,4:3,5:2,6:1,7:1}
def branch(L,o):
    assert o==0 or o in L
    k=len(L)
    if k<=4: return "small hull"
    if k==7: return "distinct"
    if k==6:
        assert L==(2,1,1,1,1,1)
        return "one pair" if not o else "one pair with origin"
    if L==(3,1,1,1,1): return "triple"
    assert L==(2,2,1,1,1)
    return "proper and origin pairs" if o==2 else "two proper pairs"
C=Counter(branch(L,o)for L in P for o in sorted(set(L)|{0}))
assert C=={"small hull":34,"distinct":2,"one pair":1,"one pair with origin":2,
           "triple":3,"proper and origin pairs":1,"two proper pairs":2}
assert 2*6<=13 and 1+2*6<=13
print("Fixed old-fold disjoint dispatcher: nine predecessor replays, 15 numerical partitions and 45 zero-label patterns.")
