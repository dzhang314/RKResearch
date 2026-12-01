"""Exact additional ghost-group epoch counts and symbolic tail receipts."""
from collections import Counter
from itertools import combinations
from sympy import symbols,integrate,cancel,expand
slots=set(range(9))
three=Counter()
for group in combinations(range(9),3):
    a=max(slots-set(group))
    three[1+int(max(group)>a)]+=1
assert three=={1:56,2:28}
two=Counter()
for ghost in combinations(range(9),2):
    for live in combinations(sorted(slots-set(ghost)),2):
        b,a=sorted(slots-set(ghost)-set(live))[-2:]
        if max(ghost)<a or max(live)<a:
            two['short']+=1
        elif min(live)>a:
            two['late']+=1
        elif min(live)>b:
            two['between']+=1
        else:
            assert max(live)>a and max(ghost)>a and min(live)<b
            two['cross']+=1
assert [two[k]for k in ('short','late','between','cross')]==[660,21,15,60]
single=Counter()
for ghost in combinations(range(9),2):
    if max(ghost)!=8:
        single['final-single']+=1
    else:
        a,z=sorted(slots-set(ghost))[-2:]
        assert z>a and all(j in ghost or j==z for j in range(a+1,9))
        assert all(j in ghost for j in range(z+1,9))
        single['final-ghost']+=1
assert single=={'final-single':28,'final-ghost':8}
print("All ghost placements: triple 84, pair plus live repeat 756 (660/21/15/60), pair plus singletons 36 (28/8).")

T,x,w,h,y,z,a,b=symbols('T x w h y z a b')
I=lambda p,t:integrate(p,(T,0,t))
assert cancel((-h)/(-w)-h/w)==0
C=a*a-2*a*(y+z)+6*y*z
Cp=y*y-2*y*(a+z)+6*a*z
assert expand(C-Cp-(a-y)*(a+y-8*z))==0
assert expand(C.subs(z,(a+y)/8)-3*(a-y)**2/4)==0
assert expand(I((T-a)*(T-y)*(T-z),a)+a*a*C/12)==0
assert expand(I((T-a)*(T-y),a)-a*a*(3*y-a)/6)==0
E=lambda v:b*b-2*b*(a+v)+6*a*v
Q=(3*y-a)*(z-b)*E(z)-(3*z-a)*(y-b)*E(y)
assert expand(Q-(y-z)*(3*(a-b)**3+(b-3*a)*C))==0
myZ=I(T-z,z)/(y-z)
myA=I((T-a)*(T-z),a)/((y-a)*(y-z))
d3Z=-I(T*(T-z)*(T-y),z)
d3A=-I((T-a)*(T-z)*(T-y),a)
assert cancel((d3A*myZ-d3Z*myA).subs(z,3*y)-3*a*a*y*(3*y-a)**3/(16*(y-a)))==0
print("Exact common normalized ghost ratio, two-end support consequence, and both nonzero cross factors checked.")
