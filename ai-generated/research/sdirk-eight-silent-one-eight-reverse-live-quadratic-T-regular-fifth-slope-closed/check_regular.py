"""Complete exact head pivot/total-slope checks and guarded pencil sizes."""
from fifth_graph import rank_exception
from four_linear import minors
from star_slope_local import local as star
from arith_slope_loss import local as arith
from flint import fmpz,fmpq_poly
from time import monotonic

def main():
    now=monotonic()
    for f in ('star','arithmetic'):
        rank_exception(f)
        minors(f)
    q2=fmpq_poly([-1,0,2]);q3=fmpq_poly([2,-1,-4,1])
    assert q2.factor()[1]==[(q2,1)] and q3.factor()[1]==[(q3,1)]
    p=1031;u=316
    assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
    for t in (279,752):
        assert (2*t*t-1)%p==0 and 4*t%p!=0
        star(p,t,u)
        arith(p,t)
    print('Both front head pivots and total fifth slope losses excluded, full replay seconds',monotonic()-now,flush=True)

if __name__=='__main__':main()
