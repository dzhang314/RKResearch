"""Rank-safe parity remainder gates for the same actual physical doubled clock."""
from rear_star_pure_rank import *

def cut(F,P):
    a,b,c=P
    if len(F)<3:F=F+[C2.constant(0)]*(3-len(F))
    assert len(F)==3
    x,y,z=F
    return c*x-a*z,c*y-b*z
def atlas(R,P):
    z=to_z_rows(R)
    assert len(z)<=6
    return cut(z[::2],P),cut(z[1::2],P)
def mul_pair(A,B):
    x,y=A;u,v=B
    return [x*u,x*v+y*u,y*v]
def difference(A,B):return [a-b for a,b in zip(A,B)]
def determinant(A,B,C,D,P):
    M=difference(mul_pair(A,D),mul_pair(B,C))
    return cut(M,P)

def necessary(E,guards,D):
    H,U=C2.gens()
    q=to_z_rows(E['P'])
    assert len(q)==5 and not q[1] and not q[3]
    P=q[::2]
    X,Y=atlas(E['X'],P);Z,W=atlas(E['Z'],P)
    m0,m1=determinant(X,Y,Z,W,P)
    v=m0.gcd(m1)
    N=v/v.leading_coefficient()
    c=U*D
    assert N==c/c.leading_coefficient()
    a,r=divmod(m0,v);assert not r
    b,r=divmod(m1,v);assert not r
    # P2*b^2*s^2+... using the genuine line a+b*s=0.
    p0,p1,p2=P
    J=strip(p0*b*b-p1*a*b+p2*a*a,guards)
    return J,(a,b),P,(X,Y,Z,W)
