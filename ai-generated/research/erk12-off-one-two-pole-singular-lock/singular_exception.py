"""Small exceptional fibres of the exact two-pole singular resultant."""
from singular_symbolic import *
from singular_second import relation
from flint import fmpq_poly

RR=X*(X-e)
vv=2*X-e
def int_poly(f):
    L0=lcm(*range(1,16))
    d0={}
    for (i,j,k),v in f.terms():
        t=(i,j,0)
        d0[t]=d0.get(t,0)+v*(L0//(k+1))
    return C.from_dict(d0)

def reshape(p0,M):
    d0=p0.to_dict();a,b,c=p0.degrees();assert c==0
    ans=[fmpq_poly([d0.get((i,j,0),0)for j in range(b+1)])%M for i in range(a+1)]
    return trim(ans)
def trim(x):
    while x and not x[-1]:x.pop()
    return x
def rem(a,b,M):
    g,x,u=b[-1].xgcd(M);assert g==1
    a=list(a)
    while len(a)>=len(b):
        j=len(a)-len(b)
        f=(a[-1]*x)%M
        for i,c0 in enumerate(b[:-1]):a[j+i]=(a[j+i]-f*c0)%M
        a.pop();trim(a)
    return a
def gcd(a,b,M):
    while b:a,b=b,rem(a,b,M)
    if not a:return []
    u,x,y=a[-1].xgcd(M);assert u==1
    return [(v*x)%M for v in a]
def describe(R):
    return [[str(w)for w in v.coeffs()]for v in R]
def fibre(Q0,tests):
    M=fmpq_poly(Q0)
    R=[]
    for t in tests:
        R=gcd(R,reshape(t,M),M)
    return R

def proof():
    a,b,good,factors=relation()
    powers=[int_poly(P*RR*(vv**j-(q*e)**(j-1)*vv))for j in (3,4)]
    for Q in [[-2,0,3],[-5,0,9],[-4,0,7]]:
        M=fmpq_poly(Q)
        assert len(M.factor()[1])==1
        rr=fibre(Q,[a,b,*powers])
        assert rr==([fmpq_poly(),fmpq_poly([1])] if Q==[-2,0,3] else [fmpq_poly([1])])
        print("Exceptional nonresonant q factor and true-moments e gcd:",Q,describe(rr),flush=True)
if __name__=='__main__':proof()
