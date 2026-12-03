"""Full degree-seven Macaulay rank for the fixed four-copy old hull."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path

import sympy as S
from flint import nmod_mat

pr=Path(__file__).resolve().parent.parent / "dirk14-degree-seven-half-trapezoid-local-origin-old"
assert sha256((pr/"SHA256SUMS").read_bytes()).hexdigest()==(
    "7fa92f6dff5cc06dd165fbfcee0528d0754e7655cf63ccc91c4d6417f7e43239"
)
D=run_path(str(pr/"replay.py"))
e=D["fixture"]()
norm=e["norm"]
assert norm.degree()==28 and norm.is_irreducible
prime,u=139,9
assert S.isprime(prime)


def reduce_scalar(x):
    n,d=S.Rational(x).as_numer_denom()
    return int(n)*pow(int(d),-1,prime)%prime


def eval_mod(coefficients):
    ans=0
    for x in coefficients:
        ans=(ans*u+reduce_scalar(x))%prime
    return ans


def element(x):
    return eval_mod(x.to_list())


assert eval_mod(norm.all_coeffs())==0
c,h,g=([element(x) for x in e[k][:11]] for k in ("c","h","g"))
A=[[element(x) for x in row] for row in e["A"][:11]]
oldX=[(1-c[i])%prime for i in (0,7,9,10)]
assert oldX==[1,0,56,131]
print("Actual degree-28 old field reduces at 139, primitive 9, with measured first-four reflected sites 1,0,56,131.",flush=True)

# These seven literal old vectors are independent already
# on the first eleven fixed physical coordinates.  They
# all have zero new twelfth entry in the targeted bank.
cols=[[hi*ci**j%prime for ci,hi in zip(c,h)] for j in (0,1,2)]
rho=[(sum(a*x**6 for a,x in zip(row,c))-c[i]**7*pow(7,-1,prime))%prime
     for i,row in enumerate(A)]
cols.extend([g]+[[hi*ci**j%prime for ci,hi in zip(c,h)] for j in (3,4)]+[rho])
assert nmod_mat(list(map(list,zip(*cols))),prime).rank()==7
print("Fixed physical old first-eleven minor: F6 plus d, c*d and the sixth primitive residual have rank seven.",flush=True)

Y,s,p=S.symbols("Y s p")
mu=S.Poly(S.prod(Y-a for a in oldX)*(Y**2-s*Y+p),Y)
m=[sum(v*pow(i+j+1,-1,prime) for ((i,),v) in mu.terms()) for j in range(8)]
E=[]
for j in (0,1):
    for k in (4,5):
        js=(1,2,3,k)
        T=S.Matrix([[m[i+a] for a in js] for i in range(3)]+
                   [[m[j+a+1]*pow(a+1,-1,prime) for a in js]])
        E.append(S.Poly(T.det(method="domain-ge"),s,p,modulus=prime))
assert [f.total_degree() for f in E]==[4]*4
# Homogenize all four degree-four equations to degree four
# (implicit third exponent), then multiply each by all ten
# homogeneous cubics.  This produces a genuine 40 x 36
# homogeneous-degree-seven matrix, not an affine modular
# solution count.
mon=[(i,j) for i in range(8) for j in range(8-i)]
lookup={a:i for i,a in enumerate(mon)}
rows=[]
for f in E:
    for a in range(4):
        for b in range(4-a):
            row=[0]*len(mon)
            for (i,j),v in f.terms():
                row[lookup[(i+a,j+b)]]=int(v)%prime
            rows.append(row)
assert len(rows)==40 and len(mon)==36
assert nmod_mat(rows,prime).rank()==36
print("Four actual primitive contact determinants: their homogeneous degree-seven Macaulay matrix has rank 36/36 over F_139.",flush=True)
