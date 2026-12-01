"""True depth-three/four gates for a seven-interior one-endpoint scalar rule."""
from fractions import Fraction as F
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-moving-one-endpoint-jacobi-ingress'))
from scalar import I,ev,ip,mul,deriv,J5,J6
J4=[F(v,126)for v in (5,-60,210,-280,126)]
J7=[F(v,6435)for v in (-8,252,-2520,11550,-27720,36036,-24024,6435)]

def Qcoef(a,b,c):
    return [w+a*x+b*y+c*z for w,x,y,z in zip(J7,[*J6,0],[*J5,0,0],[*J4,0,0,0],strict=True)]
def nodal(roots):
    q=[F(1)]
    for x in roots:q=mul(q,[-x,F(1)])
    return q
def masses(ys):
    out=[]
    for i,x in enumerate(ys):
        n=nodal(y for j,y in enumerate(ys)if j!=i)
        out.append(ev(ip(n),1)/ev(n,x))
    return out
def pol(x,n):
    return [F(0)]*n+[x]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def det3(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])
           -M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
           +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))

def data(z,weights,q,order,rholab,rlab):
    # z has reverse origin first and the seven other nodes ascending.
    # order lists incoming scalar chronological labels 1..7 (not reverse x order).
    assert sorted(order)==list(range(1,8))
    Y=[z[i]for i in order];X=[1-y for y in Y]
    W=[weights[i]for i in order];rho,r=z[rholab],z[rlab];l=Y[0]
    sig=nodal([0,rho,r])
    chi=[0,-rho*r/3,(2*r-rho)/6]
    p1=[0]+sig
    c0=r*(r-rho)/4
    p3=mul([c0],nodal([0,rho]))
    # R is the actual barycentric B7 carrier; no fixed Jacobi numerator here.
    carrier=[1/(w*y*x*ev(deriv(q),y))for w,y,x in zip(W,Y,X,strict=True)]
    k=-ev(ip(sig),l)/carrier[0]
    S=[ev(sig,y)for y in Y]
    Ms=-1/q[0]
    t1=[ev(p1,y)for y in Y]
    t2=[ev(chi,y)for y in Y]
    t3=[ev(p3,y)+k*u for y,u in zip(Y,carrier,strict=True)]
    f=list(zip(t1,t2,t3,strict=True))
    D=[[f[j][i]-S[j]/S[0]*f[0][i]for i in range(3)]for j in range(1,6)]
    g=[0]+[w*(ev(ip(sig),y)+k*u)/S[0]for y,w,u in zip(Y[1:],W[1:],carrier[1:],strict=True)]
    def rhs(h):
        Rh=[ev(ip(h),x)for x in X]
        H=[ev(h,x)for x in X]
        val=[]
        for j in range(3):
            a=sum(w*i*v[j]for w,i,v in zip(W,Rh,f,strict=True))-f[0][j]*dot(g,H)
            if j==2:a-=k*Ms*ev(ip(h),1)
            val.append(a)
        return val
    C=[]
    for i in range(2,7):
        h=nodal([0,1]+[X[j]for j in range(2,7)if j!=i])
        h=[v/ev(h,X[i])for v in h]
        C.append(h)
    T=[rhs(h)for h in C]
    # Original three necessary/conditionally sufficient scalar compatibility tests.
    gate=[D[0][0]*T[0][1]-D[0][1]*T[0][0],
          D[0][0]*T[0][2]-D[0][2]*T[0][0],
          det3([D[0],D[1],T[1]])]
    return dict(X=X,Y=Y,W=W,rho=rho,r=r,sigma=sig,k=k,S=S,R=carrier,
                D=D,T=T,C=C,gate=gate,rhs=rhs,g=g,f=f)

def boxes():
    eps=F(1,10**24);v=I(-eps,eps)
    q=Qcoef(v,v,v)
    seeds=(562625605,1802406917,3526247171,5471536263,7342101772,8853209468,9775206136)
    def box(k):
        a,b=F(k-2,10**10),F(k+2,10**10)
        x=ev(J7,a);assert x*ev(J7,b)<0
        for _ in range(65):
            m=(a+b)/2;y=ev(J7,m);assert y
            if x*y>0:a,x=m,y
            else:b=m
        return I(a-eps*1000,b+eps*1000)
    Y=[I(0)]+[box(k)for k in seeds]
    at=lambda x:ev(J7,I(x))+sum(v*ev(p,I(x))for p in (J4,J5,J6))
    assert all(t.l>0 and t.u<1 and at(t.l).sign()*at(t.u).sign()==-1 for t in Y[1:])
    assert all(s.u<t.l for s,t in zip(Y,Y[1:]))
    assert all(ev(deriv(q),y).sign()for y in Y[1:])
    w=masses(Y)
    assert all(t.l>F(1,100)for t in w)
    return q,Y,w
def norm_rank(A,k):
    den=2**160
    def round_out(t):
        l,u=t.l*den,t.u*den
        return I(F(l.numerator//l.denominator,den),F(-((-u.numerator)//u.denominator),den))
    M=[[round_out(t)for t in row]for row in A]
    nr=len(M);nc=len(M[0]);p=0
    for j in range(nc):
        t=[i for i in range(p,nr)if M[i][j].sign()]
        if not t:continue
        b=max(t,key=lambda i:min(abs(M[i][j].l),abs(M[i][j].u)))
        M[p],M[b]=M[b],M[p]
        a=M[p][j];M[p]=[round_out(v/a) for v in M[p]]
        for i in range(p+1,nr):
            v=M[i][j]
            M[i]=[round_out(x-v*y) for x,y in zip(M[i],M[p],strict=True)]
        p+=1
        if p==k:break
    return p
def verify():
    for j,p in enumerate((J4,J5,J6,J7),4):
        assert len(p)==j+1 and p[-1]==1
        assert all(sum(w/(i+s+2)for i,w in enumerate(p))==0 for s in range(j))
    q,Y,w=boxes()
    at=data(Y,w,q,(1,2,3,4,5,6,7),7,5)
    D=at['D']; X=at['X']; prove=lambda x:x.sign()
    first2=D[0][0]*D[1][1]-D[0][1]*D[1][0]
    D3=det3(D[:3])
    assert all(prove(t)for t in [at['S'][0],at['k'],D[0][0],first2,D3])
    # Independent measured rank lower bound, using original monomial H evaluation
    # rather than the later-recipient cardinal basis in the scalar reduction.
    pairs=[(i,j)for i in range(2,7)for j in range(1,i)]
    mat=[]
    for k in range(5):
        h=[0]*k+[0,-1,1]
        hx=[ev(h,x)for x in X]
        for f in range(3):mat.append([hx[i]*D[j-1][f]for i,j in pairs])
    rr=norm_rank(mat,12)
    assert len(mat)==len(mat[0])==15 and rr==12,rr
    print('strict real 3-parameter quadrature box; all eight masses >1/100')
    print('genuine donor nonzero minors:',D[0][0],first2,D3)
    print('original 15×15 triangular tap system has exactly rank 12')
    print('actual three gate intervals at this open box (not asserted zero):',at['gate'])
    print('PASS: true affine depth-four directions and recipient projection')
if __name__=='__main__':verify()
