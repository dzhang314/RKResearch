"""Actual star cubic-head sixth read with an exact nonzero amplitude multiplier."""
from fifth_graph import *

def geometry_sixth():
    (EA,ET,PA,PT,Q5,J,rs),(A,B,m,ha,hb,H,D,RA,RT,Ly,*more)=geometry('star')
    E2=(yy-A)*(yy-B)
    V4=yy**4-16*yy**3+72*yy**2-96*yy+24
    hy=Az(H,4,yy)
    assert rd(V4+(8*yy-56)*hy)==rd(-9*E2)
    W=rd(D*(8*yy-56)-9*Ly)
    M=rd(-9*ley(L4,gg*yy)-D*V4)
    d2,d1=cz(D,4,2),cz(D,4,1)
    assert rd(W*hy-M)==rd(9*E2*(yy-ss)*(d2*(yy+ss)+d1))
    # With actual y5+s=-d1/d2, the factor above has all four earlier clocks as simple roots.
    print('Literal sixth paid slope nonzero: exact cubic-H4 product identity and degrees',W.degrees()[2:],M.degrees()[2:],flush=True)
    return W,M

if __name__=='__main__':geometry_sixth()
