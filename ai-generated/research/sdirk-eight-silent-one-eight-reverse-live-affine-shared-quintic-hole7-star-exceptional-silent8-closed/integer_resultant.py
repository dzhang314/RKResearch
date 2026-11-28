"""Bounded exact integer interpolation of a padded resultant, no CRT."""
from flint import fmpz,fmpz_poly,fmpq_poly
from math import lcm
from time import monotonic

def integer_rrows(A):
    t=A.to_dict()
    den=1
    for v in t.values():den=lcm(den,int(v.q))
    conv=lambda q: q.p*(den//int(q.q)) if q else fmpz(0)
    X=[fmpz_poly([conv(t.get((0,i,j),0)) for j in range(A.degrees()[2]+1)])
       for i in range(A.degrees()[1]+1)]
    assert X[-1]!=0
    return X

def padded(A,B,x,m,n):
    a=fmpz_poly([z(x) for z in A])
    b=fmpz_poly([z(x) for z in B])
    u,v=a.degree(),b.degree()
    if u<0 or v<0 or (u<m and v<n):return fmpz(0)
    R=a.resultant(b)
    if u<m:return R*(-1)**((m-u)*n)*b[v]**(m-u)
    if v<n:return R*a[u]**(n-v)
    return R

def interpolate(A,B,report=False):
    m,n=A.degrees()[1],B.degrees()[1]
    d=m*B.degrees()[2]+n*A.degrees()[2]
    AA,BB=map(integer_rrows,(A,B))
    t=monotonic()
    V=[padded(AA,BB,x,m,n) for x in range(d+1)]
    if report:print("exact padded samples",len(V),monotonic()-t,flush=True)
    X=fmpz_poly([0,1]);P=fmpz_poly([1]);Q=fmpz_poly([0]);F=fmpz(1)
    for j in range(d+1):
        q,r=divmod(V[0],F)
        assert not r
        Q+=P*q
        P*=X-j
        F*=j+1
        V=[v-u for u,v in zip(V,V[1:])]
    if report:print("exact reconstructed degree",Q.degree(),monotonic()-t,flush=True)
    return Q
