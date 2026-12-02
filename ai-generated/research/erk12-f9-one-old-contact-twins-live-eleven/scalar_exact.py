"""Exact four-site reciprocal recurrence and live scalar determinant."""
from fractions import Fraction as Q
from math import prod
from functools import reduce
from itertools import permutations
from flint import fmpq,fmpq_poly

def polmul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def nd(V):
    return reduce(polmul,([-a,1]for a in V),[1])
def core(s,t,x,l):
    if l in (0,Q(1,2),Q(1,3),Q(1,4)):return
    if 0 in (s,t,x,s-1,t-1,x-1,s-t,s-x,t-x):return
    A=l**4*(24*x*x-192*x+144)+l**3*(-14*x*x+184*x-168)+l*l*(2*x*x-58*x+73)+l*(6*x-14)+1
    B=l**4*(120*x*x-96*x)+l**3*(-70*x*x+80*x)+l*l*(10*x*x-22*x)+2*l*x
    C=l**4*(-96*x**3+72*x*x)+l**3*(24*x**3-42*x*x)+6*l*l*x*x
    D=l**4*(72*x**4-48*x**3)+24*l**3*x**3
    q=A*s*t+B*(s+t)+C
    if not q:return
    r=-(B*s*t+C*(s+t)+D)/q
    if r in (0,1,s,t,x)or abs(r)>20:return
    Y=(s,t,r,x)
    from model import nd,ev
    N=nd(Y)
    M=[(2*l-1)*(3*l-1)*(4*l-1),2*l*x*(3*l-1)*(4*l-1),6*l*l*x*x*(4*l-1),24*l**3*x**3]
    G=[sum(M[i]*N[j+i+1]for i in range(4-j))for j in range(4)]
    ga=[ev(G,y)/y for y in Y]
    if not all(ga):return
    assert [sum(g*y**(j+1)/prod(y-z for z in Y if z!=y) for y,g in zip(Y,ga)) for j in range(4)]==M
    ga=[g/ga[0]for g in ga]
    if max(map(abs,ga))>200 or min(map(abs,ga))<Q(1,1000):return
    return Y,tuple(ga),l
def coeffs(y,ga):
    def vec(V):
        return [sum(x*(fmpq(1,i+j+1))for i,x in enumerate(V))for j in range(4)]
    v=[vec(nd(y[:i]+y[i+1:]))for i in range(4,8)]
    return [vec(nd(y))]+[[a-b*g for a,b in zip(v1,v[0])]for g,v1 in zip(ga[1:],v[1:])]
S4=[(v,(-1)**sum(v[i]>v[j]for i in range(4)for j in range(i+1,4)))for v in permutations(range(4))]
def quad_q(v,ga):
    q=fmpq_poly([0,1])
    v=list(map(lambda x:fmpq(x.numerator,x.denominator),v))
    ga=list(map(lambda x:fmpq(x.numerator,x.denominator),ga))
    A=coeffs([fmpq_poly(),fmpq_poly([1]),q,2*q-1]+[q*r for r in v],ga)
    det=sum(c*prod(A[i][j]for i,j in enumerate(pi))for pi,c in S4)
    return A,det
