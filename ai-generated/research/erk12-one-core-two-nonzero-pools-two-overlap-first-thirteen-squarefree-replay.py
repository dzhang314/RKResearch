"""First proper13: shared K gate for a known squarefree foreign profile."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="fffe1db83b8c851a7a82a4bc2a06de599774d46b5d10fea6b6ab6909c40e3922"
sys.argv=[str(prior),*sys.argv[2:]]
bank={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),bank)

old=bank["old"]
masks=[j for size in (2,3,4) for j in combinations(range(5),size)]
# Size 3 was already checked by the predecessor. Use its exact K test
# on the full size range to give one canonical receipt for this consumer.
roles=[(rr,j) for rr in old["roles"] for j in masks]
assert old["receipt"]("both totals d2 first-thirteen squarefree K",[
    (roles,bank["rank_pair"]),
    (roles,bank["true_pole"]),
])==[(750,236,27),(750,137,2)]
