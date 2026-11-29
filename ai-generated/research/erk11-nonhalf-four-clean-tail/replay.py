#!/usr/bin/env python3
"""Success requires exact python-flint 0.9.0, no floating point or sampling."""
from itertools import permutations
from math import gcd, lcm, prod
import flint

assert __debug__, "do not disable the exact assertions"
F, U = flint.fmpq, flint.fmpq_poly
P = flint.fmpq_mpoly_ctx.get(('t', 'y', 'r', 'x'))
t, y, r, x = P.gens()
zero = P.from_dict({})

def integ(f, shift=0):
    data = {}
    for (a, b, c, d), v in f.to_dict().items():
        key = (a,b,c,0)
        data[key] = data.get(key,0) + v/(d+1+shift)
    return P.from_dict(data)

def det(rows):
    return sum(((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:]) *
                prod(row[i] for row,i in zip(rows,p))
                for p in permutations(range(len(rows)))), zero)

def coeff(f, idx, power):
    data = {}
    for k,v in f.to_dict().items():
        if k[idx] == power:
            data[k[:idx]+(0,)+k[idx+1:]] = v
    return P.from_dict(data)

def resultant(f,g,idx):
    a,b = f.degrees()[idx],g.degrees()[idx]
    A = [coeff(f,idx,i) for i in range(a,-1,-1)]
    B = [coeff(g,idx,i) for i in range(b,-1,-1)]
    return det([[zero]*j+A+[zero]*(b-1-j) for j in range(b)]+
               [[zero]*j+B+[zero]*(a-1-j) for j in range(a)])

def specialize_y1(f):
    data={}
    for (a,b,c,d), v in f.to_dict().items():
        assert c == 0 and d == 0
        data[a] = data.get(a,0)+v
    return U([data.get(a,0) for a in range(max(data)+1)])

def primitive(f):
    den=lcm(*(int(a.denominator) for a in f))
    ints=[int(a*den) for a in f]
    content=gcd(*ints)*(1 if ints[-1]>0 else -1)
    return U([a//content for a in ints]), F(content,den)

def prem(f,g,idx):
    degree=g.degrees()[idx]
    lead=coeff(g,idx,degree)
    var=P.gens()[idx]
    while not f.is_zero() and f.degrees()[idx] >= degree:
        power=f.degrees()[idx]
        f=lead*f-coeff(f,idx,power)*var**(power-degree)*g
    return f

Q=2*(t-2)*(1-x)**2+3*y*(1-x)-t*y*y
k2,k1,k0=[(3,4,6)[2-i]*coeff(Q,3,i) for i in (2,1,0)]
K=k2*r*r+k1*r+k0
disc=k1*k1-4*k2*k0
assert disc == -32*(t-2)**2-48*(t-2)*y+144*(t-1)**2*y*y
assert integ(x*(2*(t-2)*x*x+3*x-t)).is_zero()
W=x*(1-x)*(x-1+y)*Q
L=det([[integ((x-r)*W,i+j) for j in range(3)] for i in range(3)])
Projection=resultant(K,L,2)
assert K.degrees()==(1,2,2,0) and L.degrees()==(3,9,3,0)
assert Projection.degrees()==(9,24,0,0)
_, factors = Projection.factor()
assert len(factors)==1 and factors[0][1]==1
print("pivot-free r resultant: irreducible bidegree (9,24)")
rho,scale=primitive(specialize_y1(Projection))
assert scale==F(1,1291152002950656000000)
assert list(rho)==[-18848,273104,-1711730,6127901,-13870964,20661116,
                  -20310764,12738644,-4635740,747336]
assert rho(2)==8468064

R4=42*x**4-84*x**3+56*x*x-14*x+1
R5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
for R in [R4,R5]:
    for j in range(4):
        assert integ(x*(1-x)*R,j).is_zero()
jacobi={}
for (a,b,c,d), z in Q.to_dict().items():
    jacobi[(a,0,c,d)]=jacobi.get((a,0,c,d),0)+z
Q1=P.from_dict(jacobi)
Q4,Q5=prem(R4,Q1,3),prem(R5,Q1,3)
D=coeff(Q4,3,0)*coeff(Q5,3,1)-coeff(Q4,3,1)*coeff(Q5,3,0)
d=U([D.to_dict().get((i,0,0,0),0) for i in range(D.degrees()[0]+1)])
quartic=U([15,-110,252,-228,70])
assert d==-32*U([-2,1])**3*quartic
cert_a=U([-29256374396201449476,171503566210943608702,
          -239184542258759153056,92798937039275656840])
cert_b=U([-36761609423714127433903,478583670162367451785298,
          -2634489643436010875305176,8076046819732238259789076,
          -15172478570433268006870916,17975608078549025250923580,
          -13168188502364689287667576,5472194804229813442746896,
          -990742663016915889716832])
assert rho*cert_a+quartic*cert_b==3263893008215103
print("repeated origin: primitive projection degree 9 and quartic give exact integer Bezout")
print("true quadratic degree drop t=2: projection numerator = 8468064 at y=1")
