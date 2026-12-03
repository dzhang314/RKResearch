"""Exact quotient and degree-preserving finite-field last-clock obstruction."""
from itertools import combinations,permutations
from math import gcd,lcm

import sympy as S
from flint import fmpz_mpoly_ctx,fmpq_mat

K=fmpz_mpoly_ctx.get(("a","b","c"),ordering="lex")
q=list(K.gens())+[K.constant(1)]
scale=lcm(*[(i+r+2)*(i+r+3)*j for i in range(9)
            for r in range(4) for j in range(1,7)])


def moment(i,den=1):
    return -sum((scale//((i+r+2)*(i+r+3)*den))*x for r,x in enumerate(q))


N=[[moment(i+j)for j in range(1,6)]for i in range(4)]+[
   [moment(i+j+1,j+1)for j in range(1,6)]for i in range(3)]
P=[(p,(-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5)))
   for p in permutations(range(5))]
minors=[]
for I in combinations(range(7),5):
    d=K.constant(0)
    for p,s in P:
        a=K.constant(s)
        for i,j in enumerate(p):
            a*=N[I[i]][j]
        d+=a
    assert not d.is_zero()
    minors.append(d)
assert len(minors)==21


def monomials(D):
    return [(a,b,d-a-b)for d in range(D,-1,-1)
            for a in range(d,-1,-1) for b in range(d-a,-1,-1)]


mons=monomials(6)
address={v:i for i,v in enumerate(mons)}
rows=[]
for f in minors:
    for m in monomials(1):
        row=[0]*len(mons)
        for u,v in f.to_dict().items():
            idx=tuple(a+b for a,b in zip(m,u))
            row[address[idx]]=int(v)
        div=gcd(*row)
        assert div
        rows.append([x//div for x in row])
assert len(rows)==len(mons)==84
R,rank=fmpq_mat(rows).rref()
assert rank==49
piv={next(j for j in range(len(mons))if R[i,j]):i for i in range(rank)}
free=[i for i in range(len(mons))if i not in piv]
assert [mons[i]for i in free]==monomials(4)
print("Exact rational determinant quotient: rank 49/84 with all 35 monomials of degree at most four as reduction basis.",flush=True)


def reduce_mon(m):
    i=address[m]
    if i in piv:
        return [-R[piv[i],j]for j in free]
    return [int(i==j)for j in free]


def mult(j):
    vectors=[reduce_mon(tuple(a+(k==j)for k,a in enumerate(mons[i])))for i in free]
    return fmpq_mat(list(map(list,zip(*vectors))))


T=list(map(mult,range(3)))
E=fmpq_mat([[int(mons[i]==(0,0,0))]for i in free])
orbit=[E]
for _ in range(34):
    orbit.append(T[0]*orbit[-1])
cyclic=fmpq_mat([[x[i,0]for x in orbit]for i in range(35)])
assert cyclic.det()!=0
bpoly=cyclic.solve(T[1]*E)
cpoly=cyclic.solve(T[2]*E)
norm=T[0].charpoly()
A,z=S.symbols("A z")
ip=S.Poly.from_list([S.Rational(str(norm[i]))for i in range(35,-1,-1)],A)
assert ip.degree()==35 and ip.is_irreducible
print("The actual old constant coefficient has an irreducible degree-35 eliminant; the constant vector is cyclic for exact reconstruction.",flush=True)

prime,a0=101,34
assert S.isprime(prime)


def ev(coeffs):
    a=0
    for x in reversed(coeffs):
        n,d=S.Rational(str(x)).as_numer_denom()
        a=(a*a0+int(n)*pow(int(d),-1,prime))%prime
    return a


assert ev([norm[i]for i in range(36)])==0
b0,c0=(ev([T0[i,0]for i in range(35)])for T0 in (bpoly,cpoly))
assert (b0,c0)==(36,6)
print("Good reduction of the exact old coefficient field at 101: (a,b,c)=(34,36,6).",flush=True)
Bm=[-sum(v*pow((i+r+2)*(i+r+3),-1,prime)
        for r,v in enumerate([a0,b0,c0,1]))for i in range(8)]
m=[Bm[i+1]-z*Bm[i]for i in range(7)]
F=[]
for j in (0,1):
    js=(1,2,3,4)
    X=S.Matrix([[m[i+k]for k in js]for i in range(3)]+
               [[m[j+k+1]*pow(k+1,-1,prime)for k in js]])
    F.append(S.Poly(X.det(),z,modulus=prime))
assert [f.degree()for f in F]==[4,4]
assert F[0].as_expr()==15*z**4+12*z**3-25*z**2+50*z-1
assert F[1].as_expr()==48*z**4+z**3+50*z**2-39*z-15
assert S.gcd(*F).degree()==0
print("The two original quartic primitive determinants are degree-preserved and coprime modulo 101.",flush=True)
