"""Exact scalar polynomial of the actual two late primitive columns."""
import sympy as S
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
from itertools import permutations
from functools import lru_cache
from math import prod
r=S.sqrt((15+2*S.sqrt(15))/33);s=S.sqrt((15-2*S.sqrt(15))/33)
K=QQ.algebraic_field(r,s)
U,V=K.from_sympy(r),K.from_sympy(s)
z,o=K.zero,K.one
R=[(o-U)/2,(o-V)/2,o/2,(o+V)/2,(o+U)/2]
B,b=ring("b",K)

def det(A):
    n=len(A)
    return sum(((-1)**sum(p[j]>p[k]for j in range(n)for k in range(j+1,n))*
               prod((A[i][p[i]]for i in range(n)))for p in permutations(range(n))))
def solve_by_cramer(M,r):
    d=det(M);assert d
    return [det([row[:j]+[r[i]]+row[j+1:]for i,row in enumerate(M)])/d for j in range(len(M))]
def rem(x,L):
    x=list(x)
    while len(x)>4:
        l=len(x)-5;w=x.pop()
        for j in range(4):x[l+j]-=w*L[j]
    return x+[B.zero]*(4-len(x))
def i(poly):return [B.zero]+[a/(j+1)for j,a in enumerate(poly)]
@lru_cache(None)
def data(hh,ee):
    h,e=R[hh],R[ee]
    M=[ [h**(k+2)/(k+2)for k in range(5)],
        [h**(k+3)/(k+3)for k in range(5)],
        [e**(k+3)/(k+3)-h*e**(k+2)/(k+2)for k in range(5)] ]
    w=solve_by_cramer([m[:3]for m in M],[-m[4]for m in M])
    v=solve_by_cramer([m[:3]for m in M],[-m[3]for m in M])
    L=[B(a)+b*t for a,t in zip(w,v)]+[b,B.one]
    J=[B(o*t)for t in [-QQ(1,132),QQ(5,33),-QQ(10,11),QQ(25,11),-QQ(5,2),QQ.one]]
    A=[rem([B.zero]+J,L),rem([B.zero]*2+J,L),rem(i([B.zero]+L),L),rem(i([B.zero]*2+L),L)]
    return L,det(A)
if __name__=="__main__":
    for h,e in permutations(range(5),2):
        L,P=data(h,e)
        G=L[0]*sum(L[k]*R[h]**k for k in range(5))
        assert G.degree()==2 and P.degree()==6 and not P%G
        assert P.exquo(G).degree()==4
    print("all 20 exact characteristic-zero old-pair determinants degree six")
    print("both literal collision factors L4(0), L4(h) removed exactly; reduced quartic in every case")
