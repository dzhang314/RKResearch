#!/usr/bin/env python3
from eight import *
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
 _,rows,tails=eight()
Wq=quads(8)
print(len(rows),len(tails))
for k,C,W,l in rows:
 g=[(x-1)*I(x*Hprime(C,x))%p for x in C]
 print(k,Wq[k-1][0])
 print(*C);print(*W);print(*l);print(*g)
for row in tails:print(*row)
