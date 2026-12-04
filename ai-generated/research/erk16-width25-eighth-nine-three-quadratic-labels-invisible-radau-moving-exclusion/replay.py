#!/usr/bin/env python3
"""Exact determinant factors and a prime-103 saturated Radau resultant certificate."""
from itertools import permutations
from math import factorial
from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly
from sympy import Poly, jacobi, symbols

p=103
names=("a","b","c","x")
Q=fmpq_mpoly_ctx.get(names)
a,b,c,x=Q.gens()
L=(x*(x-1))**8
for _ in range(8):
    L=L.derivative(3)
L=L/factorial(8)
Lp=L.derivative(3)
beta=x*Lp

def ev(f,v):
    return f.compose(a,b,c,v)

def moment_row(mask,v):
    row=[]
    for j in range(5):
        r=Q.constant(0)
        for (d1,d2,d3,k),h in mask.to_dict().items():
            r += Q.from_dict({(d1,d2,d3,0):h/fmpq(k+j+1)}) * v**(k+j+1)
        row.append(r)
    return row

signed=[]
for perm in permutations(range(5)):
    parity=sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
    signed.append((-1 if parity%2 else 1,perm))
def determinant(rows):
    r=Q.constant(0)
    for sign,perm in signed:
        v=Q.constant(sign)
        for i,j in enumerate(perm):
            v *= rows[i][j]
        r+=v
    return r

beta_a,beta_b,beta_c=(ev(beta,u) for u in (a,b,c))
q3=x*(x-a)*(x-b)
ra,rb,rc=(moment_row(q3,u) for u in (a,b,c))
rows=[moment_row(x,a),moment_row(x*x,a),moment_row(x*(x-a),b),
      [beta_a*y-beta_b*w for w,y in zip(ra,rb)]]
D0=determinant(rows+[[beta_a*z-beta_c*w for w,z in zip(ra,rc)]])
q4=q3*(x-c)
ra,rb,rc=(moment_row(q4,u) for u in (a,b,c))
D1=determinant(rows+[
    [(b-a)*beta_a*beta_b*z-(c-a)*beta_a*beta_c*y+(c-b)*beta_b*beta_c*w
     for w,y,z in zip(ra,rb,rc)]])
div0=a**8*b**3*c*(a-b)**3*(a-c)*(b-c)*ev(Lp,a)
div1=a**8*b**4*c*(a-b)**4*(a-c)*(b-c)
D0,r0=divmod(D0,div0)
D1,r1=divmod(D1,div1)
assert not r0 and not r1
assert D0.degrees()==(12,9,5,0) and D1.degrees()==(19,16,6,0)
assert max(j+k for (i,j,k,l) in D0.to_dict())==13
assert max(j+k for (i,j,k,l) in D1.to_dict())==21

M=nmod_mpoly_ctx.get(names,p)
aa,bb,cc,xx=M.gens()
def red(z):
    d={}
    for inds,v in z.to_dict().items():
        v0=int(v.numerator)%p
        v1=int(v.denominator)%p
        assert v1
        d[inds]=v0*pow(v1,-1,p)%p
    return M.from_dict(d)
def uni(a):
    ans=[0]*(a.total_degree()+1)
    for (i,j,k,l),v in a.to_dict().items():
        assert (j,k,l)==(0,0,0)
        ans[i]=v
    return nmod_poly(ans,p)
Y=symbols("Y")
def jpoly(k):
    cs=Poly(jacobi(k,1,0,2*Y-1),Y).all_coeffs()
    return sum(int(v)%p*xx**(k-j) for j,v in enumerate(cs))
F,G=jpoly(7),jpoly(8)
Fa=F.compose(aa,bb,cc,aa)
Ga=G.compose(aa,bb,cc,aa)
Lf=red(ev(Lp,a))
Fu,Lfu,Gu=map(uni,(Fa,Lf,Ga))
assert (Fu.degree(),Lfu.degree(),Gu.degree())==(7,7,8)
assert Fu.gcd(Lfu).degree()==Fu.gcd(Gu).degree()==0
q,rr=divmod(Fa*G-Ga*F,xx-aa)
assert not rr
qb=q.compose(aa,bb,cc,bb)
qc=q.compose(aa,bb,cc,cc)
r,rr=divmod(qc-qb,cc-bb)
assert not rr
assert qb.degrees()[1]==7 and r.degrees()[2]==6
assert red(D0).degrees()==D0.degrees() and red(D1).degrees()==D1.degrees()
outs=[]
for D,n,o in [(D0,78,1295),(D1,126,1974)]:
    E=red(D).resultant(r,"c")
    assert E.degrees()[1]==n
    O=uni(E.resultant(qb,"b"))
    assert O.degree()==o
    outs.append(O)
def monic(f):
    return f * pow(int(f.leading_coefficient()),-1,p)
gcd=outs[0].gcd(outs[1])
expected=monic(Fu**29*Lfu**30)
assert gcd == expected
print("Exact rational minor factors and two-variable degree bounds verified.")
print("Prime 103: nested resultant degrees 1295 and 1974, both sharp.")
print("The monic modular gcd is exactly monic(J7^29 * L8prime^30), degree 413.")
