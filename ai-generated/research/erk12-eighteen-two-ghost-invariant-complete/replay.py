from itertools import combinations, permutations
from math import prod

p = 181
assert all(p % i for i in range(2, 14))
D = [-1,20,-120,300,-330,132]
roots = [x for x in range(p) if sum(a*pow(x,j,p) for j,a in enumerate(D)) % p == 0]
assert roots == [52,81,91,101,130] and D[-1] % p
assert all((d*pow(d,-1,p)) % p==1 for d in range(2,7))

def primitive(a,b,x,j):
    return (pow(x,j+4,p)*pow(j+4,-1,p) -
            (a+b)*pow(x,j+3,p)*pow(j+3,-1,p) +
            a*b*pow(x,j+2,p)*pow(j+2,-1,p))%p

def det(rows):
    (a,b,c),(d,e,f),(g,h,i) = rows
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p

residues = []
for u,v in permutations(roots,2):
    for a,b in combinations([x for x in roots if x not in (u,v)],2):
        residues.append(det([[primitive(a,b,u,j), pow(u,j+1,p)*(u-a)*(u-b),
                              primitive(a,b,v,j)] for j in range(3)]))
assert len(residues)==60 and all(residues) and prod(residues)%p==105

# Exact cleared cubic determinant: degree in each variable <= 7.
for u in range(-4,4):
    for v in range(-4,4):
        assert (-u**3)*(3*v**4-4*u*v**3)-(-u**4)*(2*v**3-3*u*v**2) == -3*u**3*v**2*(v-u)**2
print("Exact two-row cubic rank. Split-181: 60/60 nonzero two-exception Lobatto minors; product 105.")

