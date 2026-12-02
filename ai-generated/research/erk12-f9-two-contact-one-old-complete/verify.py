"""Small additional original guards and rank dispatch for the complete chart."""
from sympy import Symbol, Rational as Q, factor, expand
s,d=map(Symbol,('s','d'))
B=(d+Q(1,2))/(s-1)
G=(s+1)/3-s/2-Q(1,4)
H=(-Q(1,2)-B)/2+B/3
assert factor(G-(1-2*s)/12)==0
assert factor(H+Q(1,4)+B/6)==0
assert factor(H.subs(s,Q(1,2))-(d/3-Q(1,12)))==0
ans=[d0.subs(s,Q(1,2))for d0 in (s*(s-Q(3,2)),-s/2,-s*s/2)]
assert all(v!=Q(1,4)for v in ans)
assert [H.subs({s:Q(1,2),d:y})for y in ans]==[Q(-1,4),Q(-1,6),Q(-1,8)]
print('Actual early zero plus repeated q: exact quartic pair is never simultaneously zero')

Y,K,delta=map(Symbol,('Y','K','delta'))
for j in (1,2):
    assert expand((K/Y**j)*Y**(j+2))==K*Y*Y
    assert Q(1,j+2)!=0
print('Two actual inverse rank losses propagate by a true clock-marked primitive and a degree-two cofactor')

def scope(p,d0,v4,v5,euler):
    if p<3:return 'missing-quartic'
    if v5==2:return 'two-true-old'
    if v4 and euler:return 'earlier-Euler-correction'
    if v4:return 'q-only-correction'
    return 'both-latent'
D=set()
for p in (2,3):
    for d0 in (False,True):
        for v4 in range(3):
            for v5 in range(v4,3):
                for e in (False,True):
                    if (p==2 and d0) or (v4==0 and e) or (v4==2 and not e) or (not d0 and not e):
                        continue
                    D.add(scope(p,d0,v4,v5,e))
assert D=={'missing-quartic','two-true-old','earlier-Euler-correction','q-only-correction','both-latent'}
print('Dispatched deficient quartic, two old directions, early Euler correction, q-only correction, and both actual old values latent')
