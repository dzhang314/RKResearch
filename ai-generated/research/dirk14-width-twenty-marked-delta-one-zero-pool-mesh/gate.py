from fractions import Fraction as Q
from itertools import product
from math import comb
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")

def gram_solve():
    b=[[Q(1,i+j+1) for j in range(7)]+[Q(1)] for i in range(7)]
    for j in range(7):
        i=next(i for i in range(j,7) if b[i][j])
        b[j],b[i]=b[i],b[j]
        p=b[j][j]
        b[j]=[r/p for r in b[j]]
        for i in range(7):
            if i!=j:
                p=b[i][j]
                b[i]=[r-p*s for r,s in zip(b[i],b[j])]
    return [x[-1] for x in b]
if mode=="fast":
    ker=[sum((2*j+1)*(-1)**(j-i)*comb(j,i)*comb(j+i,i)
             for j in range(i,7)) for i in range(7)]
else:
    ker=gram_solve()
assert sum(ker)==49 and all(sum(Q(a,i+j+1) for i,a in enumerate(ker))==1 for j in range(7))
print("Ordinary degree-six endpoint kernel coefficients:",[int(q) for q in ker],"value at endpoint 49.")

if mode=="fast":
    ingress=[(r,19-2*r,7-(19-2*r)) for r in range(7,10)]
    closed=[r for r,k,v in ingress if v>=6 or v>=4 and 7-(k-2)>=6]
    masks=[(m,5-m,14,5-m,m) for m in range(6) if m not in (1,2)]
else:
    ingress=[(r,max(k for k in range(20) if 2*r+k<=19),min(7-k for k in range(20) if 2*r+k<=19))
             for r in range(7,10)]
    closed=[]
    for r,k,v in ingress:
        lowghost=next((j for j in (4,2,0) if v>={4:6,2:4,0:0}[j]),None)
        test=v+lowghost
        if lowghost>k or test>=6 and k<4:
            closed.append(r)
    masks=sorted((m,h,d,h,s) for m,h,d,s in product(range(6),range(6),range(14,20),range(6))
                 if m+h==5 and d+h+s<=19 and s>=m and m not in (1,2))
assert ingress==[(7,5,2),(8,3,4),(9,1,6)] and closed==[8,9]
assert masks==[(m,5-m,14,5-m,m) for m in (0,3,4,5)]
print("Dirty labels, maximum retained q-clean rows, minimum retained weighted overlap:",ingress)
print("Unresolved m,h,dirty physical,ghost physical,weighted clean physical:",masks)
print("Width-20 marked delta-one zero-pool mesh and exact pair census PASS.")
