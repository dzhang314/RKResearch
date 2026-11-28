"""Exact padded integer resultant and balanced Newton interpolation."""
from flint import fmpz,fmpz_poly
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

def from_values(V):
    """Assumes the interpolant over the full given degree bound is integral."""
    a=[]
    jfac=fmpz(1)
    for j in range(len(V)):
        q,e=divmod(V[0],jfac)
        assert not e
        a.append(q)
        jfac*=j+1
        V=[y-x for x,y in zip(V,V[1:])]
    def combine(l,r):
        if r==l+1:return fmpz_poly([a[l]]),fmpz_poly([-l,1])
        m=(l+r)//2
        q,p=combine(l,m)
        Q,P=combine(m,r)
        return q+p*Q,p*P
    return combine(0,len(a))[0]

def exact_projection(A,B):
    m,n=A.degrees()[1],B.degrees()[1]
    d=m*B.degrees()[2]+n*A.degrees()[2]
    assert (m,n,d)==(15,80,4540)
    AA,BB=map(integer_rrows,(A,B))
    t=monotonic()
    V=[padded(AA,BB,x,m,n) for x in range(d+1)]
    print("exact padded samples",len(V),round(monotonic()-t,2),flush=True)
    Q=from_values(V)
    assert Q.degree()==4174
    print("exact reconstructed degree",Q.degree(),round(monotonic()-t,2),flush=True)
    return Q
