
from flint import fmpz_mod_poly_ctx
from itertools import permutations
p=113
Z=fmpz_mod_poly_ctx(p); x=Z.gen()
D=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
r=D.roots()
assert D.degree()==5 and len(r)==5 and all(m==1 and a not in (0,1)for a,m in r)
n=0;q=1
for a,b,c in permutations([int(u)for u,m in r],3):
    v=(3*a*a-4*a*(b+c)+6*b*c)%p
    assert v!=0
    q=q*v%p;n+=1
assert n==60
print('Sixty distinct fixed interior triples have nonzero forward pair numerator; product',q, 'at 113.')
