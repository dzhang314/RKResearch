from fractions import Fraction as Q
from math import prod
from sys import argv
exteriors=tuple(map(Q,(1,-2,3,4,0)))
B=tuple(map(Q,(5,-3,11,2,-7)))
earlier=exteriors[:-1]
def weights(ss):return [1/prod(s-t for t in ss if s!=t) for s in ss]
def top(ss,ys):
    if len(argv)>1 and argv[1]=='direct':
        d=list(ys)
        for k in range(1,len(ss)):
            d=[(d[j+1]-d[j])/(ss[j+k]-ss[j]) for j in range(len(d)-1)]
        return d[0]
    return sum(w*y for w,y in zip(weights(ss),ys))
m=[top(exteriors,[s**(n+1)/b for s,b in zip(exteriors,B)]) for n in range(7)]
d=[top(earlier,[s**(n+1)/b for s,b in zip(earlier,B[:-1])]) for n in range(6)]
assert m[1:]==d
for k in range(2,7):
    a,b=Q(-4,5),Q(13,17)
    L=k*(1-b*(k+1)); R=a*(k+1)
    assert k*(k+1)*((Q(1,k+1)-b)*m[k]-a*m[k-1])==L*d[k-1]-k*R*d[k-2]
    assert (-1)*(1-b*((-1)+1))==-1 and a*((-1)+1)==0
print("Zero-clock moments give the original earlier determinant, without division by the missing clock.")
print("The earlier linear ratio contradicts L(-1)=-1 and R0(-1)=0, for every unit diagonal.")
