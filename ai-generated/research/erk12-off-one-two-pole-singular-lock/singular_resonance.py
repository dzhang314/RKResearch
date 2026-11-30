"""Exact integral resonance and homogeneous eigenbranches in the singular chart."""
from singular_exception import C,e,q,X,L,N,P,B,J,D,poly,lcm,comb,eps,gcd,reshape,describe,fibre,int_poly,fmpq_poly,trim
from flint import fmpz_poly

def powers(cf):
    z=2*X-e
    return [int_poly(cf*X*(X-e)*(z**j-(q*e)**(j-1)*z))for j in (2,3,4)]

def solve_res(k,Q):
    K=fmpq_poly(Q)
    a=[sum(comb(m,i)*J[m]*N**(m-i)*L**(5-m)for m in range(i,6))for i in range(6)]
    p=sum((60//(i-k))*a[i]*(L*X-N)**i for i in range(6)if i!=k)
    pp=(L-N)**k*p-eps(p)*(L*X-N)**k
    g=fibre(Q,[a[k],*powers(pp)])
    assert g==[fmpq_poly([1])]
    if k:
        r=fibre(Q,[L-N,*powers((X-1)**k)])
    else:
        r=[fmpq_poly([1])]
    assert r==[fmpq_poly([1])]
    print('Resonance k, q defining poly, both guarded e gcds 1:',k,Q,flush=True)

if __name__=='__main__':
    for j in range(6):
        fa=fmpz_poly([-j-2,0,2*j+5]).factor()[1]
        for f,m in fa:
            Q=list(map(int,f.coeffs()))
            solve_res(j,Q)
