"""Exact four-old-clock scalar bank for the nonuniform k+=3 DIRK14 mask."""
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

source=Path(argv[1]).resolve()
assert sha256(source.read_bytes()).hexdigest()==(
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d"
)
shared=run_path(str(source))
p=1237
roots=[184,435,507,731,803,1054]
inv,hull,ev,card,J,det,*_=shared["helpers"](p,roots)
linprod=shared["binary_linprod"]
resultant=shared["binary_resultant"]

count=0
hull_units=cardinal_units=lead_units=resultant_units=1
for T in combinations(roots,4):
    K=hull([0,*T])
    Jk={t:J(K,t) for t in T}
    assert all(Jk.values())
    hull_units=hull_units*prod(Jk.values())%p
    nums={t:[-Jk[t]*c%p for c in linprod([s for s in T if s!=t],p)] for t in T}
    Jfit={t:[sum(J(card([0,*T],s),t)*nums[s][j] for s in T)%p
             for j in range(4)] for t in T}
    for y in [s for s in roots if s not in T]:
        omega={t:J(card([0,*T,y],t),y) for t in T}
        assert all(omega.values())
        cardinal_units=cardinal_units*prod(omega.values())%p
        F=[sum(omega[t]*nums[t][j] for t in T)%p for j in range(4)]
        assert F[-1]
        lead_units=lead_units*F[-1]%p
        for Q in combinations(T,3):
            coeff={t:inv(Jk[t]*prod(t-s for s in Q if s!=t)) for t in Q}
            G=[sum(coeff[t]*((Jfit[t][j] if j<4 else 0)
                             +(t*Jfit[t][j-1] if j else 0)) for t in Q)%p
               for j in range(5)]
            v=resultant(F,G,det)
            assert v,(T,y,Q)
            resultant_units=resultant_units*v%p
            count+=1
assert (count,hull_units,cardinal_units,lead_units,resultant_units)==(120,330,532,777,584)
print("three-forward nonuniform scalar bank:",p,count,
      [hull_units,cardinal_units,lead_units,resultant_units])
