#!/usr/bin/env python3
"""At each exact known six-body rule, solve the old normalized parameter exactly."""
import runpy,sympy as s
from pathlib import Path
from itertools import permutations,combinations
from fractions import Fraction as Q
M=runpy.run_path(str(Path(__file__).with_name('top-fiber.py')))
poly,mom,add,sc,mul=M['poly'],M['mom'],M['add'],M['sc'],M['mul']
a=s.Symbol('a')
n=5*a*a-a-1
v=10*a*a-8*a+1
gnum=3*(2*a-1)
gden=2*n  # the normalized g is 1/(2t) = 3(2a−1)/(2n)
mp=[n**3*(10*a*a-32*a+13)*v**3,216*(a-1)*(2*a-1)**3*(5*a-2)*v**3,
    27*(2*a-1)**3*(4*a-1)*(10*a-7)*n**3]
den=2*n
pts=[gnum,n,den-gnum]
def values(p,z):
    return sum(E*sum(s.Rational(q)*s.Rational(z)**j*x**j*den**(6-j) for j,q in enumerate(p)) for E,x in zip(mp,pts,strict=True))
def probe(C):
    B=poly(C); M1,M2=mom(B,1,1),mom(B,1,2); assert M2
    Hh=Q(M1,M2)
    tested=0
    for z,u in permutations(C,2):
      rem=tuple(x for x in C if x not in (z,u))
      for c,d in combinations(rem,2):
        P=poly((z,u,c,d))
        nu=tuple(mom(P,i+1,3) for i in range(4))
        det=nu[0]*nu[2]-nu[1]*nu[1]
        assert det
        mu=lambda i,j:mom(P,j+1,i)
        beta=lambda i:6*(mu(i,0)*nu[1]-mu(i,1)*nu[0])/det
        U=(0,*P)
        def T(F):
          return Hh*mom(F,0,3)/12-mom(F,0,2)/4+(Hh*beta(2)-beta(1))*mom(F,0,5)/120
        W=(0,*U)
        A=add(sc(U,T(W)),sc(W,-T(U)))
        E=s.Poly(values(A,z),a)
        roots=E.ground_roots()
        for rt in roots:
            rr=Q(rt)
            K=M['mini'](rr)
            if K and u not in tuple(q*z for q in K[0]):
                print('regular rational cut:',C,'a,z,u,c,d:',rr,z,u,c,d,flush=True)
        tested+=1
    print(C,tested,flush=True)
if __name__=='__main__':
    for l in Path('bodies120.txt').read_text().splitlines():
        C=tuple(map(Q,l.split('/ ')[0].split()[1:]))
        probe(C)
