"""Ordinary star eighth, true symmetric pair and visibility-independent w cuts."""
from regular_model import *
from check_regular_finite import divide,cj
from functools import lru_cache

def mul(A,B):
    f=[zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            f[i+j]+=a*b
    return tuple(map(red,f))

def I(A,j=0):return red(sum(a/(i+j+1) for i,a in enumerate(A)))

def det2(A,B):return red(A[0]*B[1]-A[1]*B[0])

def pguard(U,V):
    d=red(V*cj(V))
    A,E=divmod(red(U*cj(V)),d)
    if E:return None
    assert red(A*V)==U
    return A

def strip(U,guards):
    exps=[]
    for V in guards:
        e=0
        while U:
            A=pguard(U,V)
            if A is None:break
            U=A;e+=1
        exps.append(e)
    return U,tuple(exps)

@lru_cache(None)
def star8():
    q,Z,gs,_=model()
    G=Z[2]
    G0,G1=[coeff(G,4,j) for j in range(2)]
    a,b,x=map(red,(2+2*t,3+4*t,1-g))
    N4=(one,)
    for c in (g*a,g*b,g*s):
        N4=mul(N4,(-c,one))
    N4=mul(N4,(g*G0,G1))
    assert N4[-1]==G1
    nA,nB=gs[2:4]
    K=Kcoeff(r)+[zero]
    H=tuple(red(nA*a+nB*b) for a,b in zip((1,-20,90,-140,70),K))
    h3,h4=H[3:]
    A=ev(H,r);B=I(H)
    assert A==gs[6] and B==nB
    for j in range(4):assert I(H,j)==red(B*r**j)
    m4,m5=[red(I(H,j)-B*r**j) for j in (4,5)]
    y0=x-g
    # Here the formal last variable is sigma, used only in this quotient.
    c,d=y0-g*y,y0+g*y
    raw=red((1-y)*ev(H,c)-(1+y)*ev(H,d)+2*y*(2-y*y)*ev(H,x))
    f=divide(raw,y*(1-y*y))
    j,k=[coeff(f,4,i) for i in (0,2)]
    assert f==red(j+k*y*y) and k==red(2*g**4*h4)
    # Clear gamma^2 times the symmetry denominator in the full pair.
    pad=red(2*g*g*h4)
    pair=(red(pad*y0*y0+j),red(-2*pad*y0),pad)
    E7=mul(mul(N4,(-x,one)),pair)
    a,b=E7[-1],E7[-2]
    assert a==red(pad*G1)
    Er=ev(E7,r)
    Is=[I(E7,i) for i in range(3)]
    Js=[red(A*Is[i]-B*r**i*Er) for i in range(3)]
    def rows(M,U,V):
        i0,i1,i2=M
        return ((red(h4*i0),red(a*U-h4*i1)),
                (red(-a*U+h3*i0+h4*i1),red(b*U+a*V-h3*i1-h4*i2)))
    Row=rows(Js,red(A*m4),red(A*m5))
    Unit=rows(Is,m4,m5)
    v=(one,-r)
    m=(h4,red(h3+h4*r))
    assert all(Row[i][j]==red(A*Unit[i][j]-B*Er*m[i]*v[j])
               for i in range(2) for j in range(2))
    u=red(m[0]*det2(v,Unit[1])+m[1]*det2(Unit[0],v))
    Xi=red(A*det2(*Unit)-B*Er*u)
    assert det2(*Row)==red(A*Xi)
    return q,Xi,(G0,G1,j,k,pad),(H,N4,E7,Row),gs

if __name__=="__main__":
    q,Xi,ps,data,gs=star8()
    print('exact raw Xi',Xi.degrees(),flush=True)
    X,e=strip(Xi,gs[:7]+(ps[1],))
    print('stripped Xi',X.degrees(),e,flush=True)
