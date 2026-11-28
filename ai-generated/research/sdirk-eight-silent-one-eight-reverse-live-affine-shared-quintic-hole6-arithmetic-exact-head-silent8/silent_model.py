"""True normal silent-eighth signed determinant for actual hole six."""
from regular_model import *
from check_regular_finite import divide, cj
from functools import lru_cache

def mul(A,B):
    f=[zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            f[i+j]+=a*b
    return tuple(map(red,f))

def I(A,j=0):
    return red(sum(a/(i+j+1) for i,a in enumerate(A)))

def det(A):
    u,v,w=A
    return red(sum(u[j]*(v[(j+1)%3]*w[(j+2)%3]-v[(j+2)%3]*w[(j+1)%3])
                   for j in range(3)))

@lru_cache(None)
def silent_model():
    q,Z,gs,_=model()
    G=Z[2]
    G0,G1=[coeff(G,4,i) for i in range(2)]
    a,b,x=map(red,(2+2*t,3+4*t,1-g))
    E=(one,)
    for c in (g*a,g*b,g*s,x):
        E=mul(E,(-c,one))
    E=mul(E,(g*G0,G1))
    assert E[-1]==G1
    nA,nB=gs[2:4]
    K=Kcoeff(r)+[zero]
    H=tuple(red(nA*a+nB*b) for a,b in zip((1,-20,90,-140,70),K))
    h3,h4=H[3:]
    A=ev(H,r);B=I(H)
    assert A==gs[6] and B==nB
    for j in range(4):assert I(H,j)==red(B*r**j)
    m4,m5=[red(I(H,j)-B*r**j) for j in (4,5)]
    assert m4==red(nA/630-nB*L4(r)/70)
    Is=[I(E,j) for j in range(5)]
    J=[red(A*Is[j]-B*r**j*ev(E,r)) for j in range(5)]
    Y=ev(E,r)
    def matrix(J,m4,m5):
        j0,j1,j2,j3,j4=J
        return ((j0,j1,j2),
                (red(h4*j1),red(h4*j2),red(h4*j3-E[5]*m4)),
                (red(h3*j1+h4*j2),red(h3*j2+h4*j3-E[5]*m4),
                 red(h3*j3+h4*j4-E[4]*m4-E[5]*m5)))
    M=matrix(J,red(A*m4),red(A*m5))
    N=matrix(Is,m4,m5)
    v=(one,r,r*r)
    us=(one,red(h4*r),red(h3*r+h4*r*r))
    assert all(M[i][j]==red(A*N[i][j]-B*Y*us[i]*v[j]) for i in range(3) for j in range(3))
    extra=red(sum(us[i]*det(N[:i]+(v,)+N[i+1:]) for i in range(3)))
    gate=red(A*det(N)-B*Y*extra)
    assert det(M)==red(A*A*gate)
    j0,j1,j2,j3,_=J
    Pivot=red(j0*j2-j1*j1)
    R=red(E[5]*A*m4-h4*j3)
    p,u0,u1=map(red,(h4*Pivot,-h4*j2*j2-j1*R,j0*R+h4*j1*j2))
    # A formal nonzero scaling of the actual missing quadratic of c7,c9.
    return q,gate,(p,u0,u1),(E,H,M,N,J,G0,G1),(A,B,h4,gs)

def trydiv(U,V):
    W=red(V*cj(V))
    P,R=divmod(red(U*cj(V)),W)
    if R:return None
    assert red(P*V)==U
    return P

def strip(U,ds):
    hist=[]
    for A in ds:
        k=0
        while U:
            P=trydiv(U,A)
            if P is None:break
            U=P; k+=1
        hist.append(k)
    return U,hist
