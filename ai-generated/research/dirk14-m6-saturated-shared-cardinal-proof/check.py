"""One collecting residue for the DIRK14 fixed five-point obstruction. Python 3.8+."""
from itertools import permutations
from math import comb, isqrt, prod

if not __debug__:
    raise SystemExit("run with assertions enabled")
p = 1361
assert all(p % k for k in range(2, isqrt(p) + 1))
r, *Y = (228, 425, 610, 752, 937, 1134)
# D=L7'/56 with L7 shifted to [0,1]; coefficients ascending.
D = [1, -27, 225, -825, 1485, -1287, 429]
assert all(56*D[k-1] == k*(-1)**(7-k)*comb(7,k)*comb(7+k,k)
           for k in range(1,8))
assert len(set([r, *Y])) == 6 and all(0 < y < p for y in [r, *Y])
assert all(sum(a*y**i for i,a in enumerate(D)) % p == 0 for y in [r, *Y])
# H=XD; B=H/(X-r), so B=hK, h=H'(r).
H = [0]+D
B = [0]*7
for i in range(6,-1,-1):
    B[i] = (H[i+1] + (r*B[i+1] if i < 6 else 0)) % p
assert all((H[i]-u+r*v) % p == 0
           for i,(u,v) in enumerate(zip([0]+B, B+[0])))
h = sum(a*r**i for i,a in enumerate(B)) % p
assert h != 0

def samples(y):
    # (h G, h JG), computed once by coefficients and once by divided differences
    g = sum(a*y**(i+1)*pow(i+1,-1,p) for i,a in enumerate(B)) % p
    j = sum(a*y**(i+2)*pow((i+1)*(i+2),-1,p) for i,a in enumerate(B)) % p
    for m, value in ((1,g),(2,j)):
        direct = sum(D[k]*r**t*y**(k-t+m)*pow(prod(range(k-t+1,k-t+m+1)),-1,p)
                     for k in range(1,7) for t in range(k)) % p
        assert value == direct
    assert g
    return g, j

g0, I0 = samples(r)
assert (g0,I0) == (1133,627)
Q = [j*pow(g,-1,p)%p for g,j in map(samples,Y)]
assert Q == [20,777,361,417,1274]
M = [[1,y,y*y,q,y*q] for y,q in zip(Y,Q)]
det = sum((-1)**sum(i>j for a,i in enumerate(perm) for j in perm[a+1:]) *
          prod(M[i][j] for i,j in enumerate(perm))
          for perm in permutations(range(5))) % p
assert det == 486
print("p, r, h, h*G(r), h*JG(r):",p,r,h,g0,I0)
print("other roots:",Y,"  JG/G:",Q,"  determinant:",det)
