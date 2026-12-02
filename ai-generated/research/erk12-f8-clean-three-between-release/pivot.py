"""Independent exact highest release pivot, plus three-sensor directional replay."""
from fractions import Fraction as Q
from random import Random
rng=Random(10271)
o=Q(1)
D=lambda x:x*(x-1)
G=lambda x:x**3-x
checks=0
for i in range(180):
    s,u,w=[Q(rng.randint(-18,23),rng.randint(1,15))for _ in range(3)]
    if len({0,1,s,u,w})!=5:continue
    ws=-D(w)*(u-w)/(D(s)*(u-s))
    wu=-D(w)*(w-s)/(D(u)*(u-s))
    assert ws*D(s)+wu*D(u)+D(w)==0
    assert ws*G(s)+wu*G(u)+G(w)==0
    a=sum(t*(y-y**4)for t,y in zip([ws,wu,o],[s,u,w]))
    assert a==-D(w)*(w-s)*(w-u) and a!=0
    checks+=1
assert checks>150
print(checks,"exact pivot samples; residual slope -D(w)(w-s)(w-u) on all guarded distinct triples")
