from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parents[1]
p="dirk14-degree-eight-five-measured-"
pins={
   "scalar-off-count":"c5e1a8f6bbca019b702e2336d3c1a47f6307d4ac1db4ef542ab269ef9b47ca42",
   "disjoint-complete-cap":"4b8473afd92ec8abf73a4b561821fc54fc4c30b35500b058ba20242910e9621e",
   "one-share-six-off-cap":"6de9708483e311eb7360092553c06ca6290c3ea9e10b60ed7fb7e62fa4bb6e03",
   "one-share-repeated-origin-cap":"adafde6da8210b06b6bf5222a05c32b5e6a31a796cf7e40015b96ea56c91a26f",
   "one-share-proper-repeat-chronology":"a982f88a5a5c09d97fccf0047caa5c93b7030ce47d8c5c67c5197a3eedf436d8",
   "one-share-off-repeat-scalar-cap":"06737c48e3dddc497a3303404c70f88c4b5c1e5eb0e492d5b697e0f333bdc956",
   "one-share-endpoint-scalar-cap":"92d073bd6af98b8f15b39ce6ffdf66d58749bffe20b888f96fbb2321db3531cf",
   "two-physical-shares-cap":"15ed8bdd4c2c749702731c7ea9f900ff80ec8ca77407b6c4017972a04d4a8937",
}
for d,pin in pins.items():
    here=base/(p+d)
    s=here/"SHA256SUMS"
    assert sha256(s.read_bytes()).hexdigest()==pin
    for line in s.read_text().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((here/f).read_bytes()).hexdigest()==h
    o=StringIO()
    with redirect_stdout(o):
        a=run_path(str(here/"replay.py"))
    assert o.getvalue()==(here/"expected.txt").read_text()
    if d=="scalar-off-count":
        Z,O,old=[a[k]for k in ("Z","O","old")]
        assert old[0]==O and all(Z<x<O for x in old[1:])
S={(h,n,7-h-n)for h in range(8)for n in range(5,8-h)}
assert S=={(0,5,2),(0,6,1),(0,7,0),(1,5,1),(1,6,0),(2,5,0)}
assert all(h<=2 and (h<2 or n==5 and r==0)for h,n,r in S)
print("Fixed thirteen-old bank: eight dependency replays, six physical/numerical support cases, no real order-fourteen attachment.")
