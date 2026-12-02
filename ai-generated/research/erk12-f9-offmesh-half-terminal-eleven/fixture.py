"""Exact real off-mesh half-terminal tableau in rational arithmetic."""
from fractions import Fraction as F
from itertools import permutations,product
from math import prod
from model import cardinal,solve,dot,ev

def interp(X,y):
    return solve([[t**j for j in range(len(X))]for t in X],y)
def det(A):
    n=len(A)
    return sum((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*prod(A[i][p[i]]for i in range(n))
                for p in permutations(range(n)))
def data(z,taps0,u,Cast):
    Z,O=Cast(0),Cast(1)
    k=Cast(F(1,3));a=2*k-1;rho=1-a; b=Cast(F(1,4))
    vv=[Cast(x)for x in [F(1,2),F(1,4),F(3,4),F(7,8),F(3,5)]]
    T=[Cast(x)for x in [F(1,8),F(2,5),F(2,3),F(0)]]+[vv[i]for i in taps0]+[k,O]
    g,w=cardinal(T)
    q=[g0*(t-a)for g0,t in zip(g,T,strict=True)]
    q=[g0/q[0]for g0 in q]
    Y=[t/b for t in T]
    s,t,r=Y[:3]
    eta=4*s/3-2
    fs,ft,fr=-s*s/4,-t*t*(3*s-2*t)/(4*s),u
    Q=interp(Y[:3],[fs,q[1]*ft,q[2]*fr])
    fv=[ev(Q,y)/gg for y,gg in zip(Y,q,strict=True)]
    L=[[],[O],[Z,Z],[O,Z,Z]]
    older=[Z,O,Z,O]+Y
    for j,y in enumerate(Y[:4]):
        a0=-2*fv[j]
        V=[y*y/2-a0,y**3/3+eta*fv[j]-a0]
        if j==0:
            p=[]
        if j==1:
            p=[V[0]/s]
        if j==2:
            p=solve([[Y[i]**k for i in (0,1)]for k in (1,2)],V)
        if j==3:
            p=solve([[Y[i]**k for i in (0,1)]for k in (1,2)],[V[k-1]-z*Y[2]**k for k in (1,2)])+[z]
        row=[y-a0-sum(p),a0,Z,Z]+p
        L.append(row)
    for j in range(4):
        assert sum(L[j+4])==Y[j] and dot(L[j+4],older)==Y[j]**2/2
        assert dot(L[j+4],[y*y for y in older])==Y[j]**3/3+eta*fv[j]
    W=[Z,Z,Z,Z]+fv
    y3=[y**3 for y in older]
    G=interp(Y[:4],[q[j]*(dot(L[j+4],y3)-Y[j]**4/4)for j in range(4)])
    H=interp(Y[:4],[q[j]*dot(L[j+4],W)for j in range(4)])
    M=[[y**j for y in Y[:4]]for j in (1,2,3)]+[fv[:4]]
    for i,y in enumerate(Y[4:9],4):
        a0=-2*fv[i]
        rhs=[y*y/2-a0,y**3/3+eta*fv[i]-a0,y**4/4+ev(G,y)/q[i]-a0,ev(H,y)/q[i]]
        p=solve(M,rhs)
        L.append([y-a0-sum(p),a0,Z,Z]+p+[Z]*(i-4))
    L.extend([[Y[i]]+[Z]*(i+3)for i in (9,10)])
    assert [len(q)for q in L]==list(range(15))
    return dict(T=T,Y=Y,q=b,k=k,rho=rho,a=1-rho,mass=w,g=g,rat=q,d=Q,fv=fv,G=G,H=H,R=L,frame=M,eta=eta)
def controls(data,Cast):
    T,Y,rho,q,R,gg,weights,G,H,fv,M=(data[k]for k in ('T','Y','rho','q','R','rat','mass','G','H','fv','frame'))
    Z,O=Cast(0),Cast(1)
    v0=[Z,O,Z,O]+Y
    v1=[Z]*4+[y*x for y,x in zip(Y,fv,strict=True)]
    v2=[Z]*4+[ev(G,y)/x for y,x in zip(Y,gg,strict=True)]
    v3=[Z]*4+[ev(H,y)/x for y,x in zip(Y,gg,strict=True)]
    # Only the first 9 scalar regulars can ever enter the prior donor columns;
    # k,1 receiving profiles of v1,v2,v3 are immaterial.
    V=[[y**4 for y in v0],v1,v2,v3]
    h=lambda x:x*(x-rho)*(2*x-rho)
    a=[w*h(1-t)for w,t in zip(weights,T,strict=True)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    W=[[sum(a[i]*c[i]**k*(dot(R[i+4],v)-(Y[i]**5/5 if j==0 else Z))
                      for i in range(9))for j,v in enumerate(V)]for k in (0,1)]
    N=[]
    for i in (4,5,6,7):
        y=Y[i]
        t=solve(M,[-y,-y*y,-y**3,-fv[i]])
        N.append(dict(list(enumerate(t))+[(i,O)]))
    A=[[sum(r*vv[i+4]for i,r in h.items())for vv in V]for h in N]
    D=[b-c[8]*cc for b,cc in zip(W[1],W[0])]
    return dict(gate=det(A[:3]+[D]),piv3=det([q[:3]for q in A[:3]]),piv4=det(A),
                A=A,D=D,base=W[0],a7=a[7],a8=a[8],c7=c[7],c8=c[8],N=N,V=V)
def pay(data,g,Cast):
    A,D,W,N=[g[k]for k in ('A','D','base','N')]
    a7,a8,c7,c8=[g[k]for k in ('a7','a8','c7','c8')]
    z=solve([[a7*(c7-c8)*q[i]for q in A[:3]]for i in range(3)],[-v for v in D[:3]])
    assert not (D[3]+a7*(c7-c8)*dot(z,[v[3]for v in A[:3]]))
    Q=[-b-a7*dot(z,[r[i]for r in A[:3]])for i,b in enumerate(W)]
    # Rank three is the *actual* rank here: the fourth original
    # read must be checked rather than paid with a singular 4x4 solve.
    y=solve([[a8*r[i]for r in A[:3]]for i in range(3)],Q[:3])
    assert Q[3]==a8*dot(y,[r[3]for r in A[:3]])
    for i,s in ((7,z),(8,y)):
        row=data['R'][i+4]
        for c,m in zip(s,N):
            for j,u in m.items():
                row[j+4]+=c*u
            row[0]-=c*sum(m.values())
    return data
def words(d,stage=5):
    from model import I
    T,Y,rho,g,w,R,F0,G,H=(d[k]for k in ('T','Y','rho','rat','mass','R','d','G','H'))
    Z,O=Y[3],Y[-1]*d['q']
    Y0=[Z,O,Z,O]+Y
    L={():([O]*15,[O])}
    K=lambda x:x*(x-rho)*(2*x-rho)
    a=[w[i]*K(1-T[i])for i in range(11)]
    b=[c*(2*(1-T[i])/rho-1)**2 for i,c in enumerate(a)]
    for n in range(1,stage+1):
        for ww in product('LY',repeat=n):
            x,p=L[ww[1:]]
            U,P=([dot(r,x)for r in R],I(p))if ww[0]=='L'else ([y*a for y,a in zip(Y0,x,strict=True)],[Z]+p)
            L[ww]=U,P
            assert U[:2]==U[2:4]
            d=[x-ev(P,y)for x,y in zip(U[4:],Y,strict=True)]
            if n<=4:
                if n==1:
                    assert all(not x for x in d)
                else:
                    Q=interp(Y[:n],[g[i]*d[i]for i in range(n)])
                    assert all(ev(Q,Y[i])==g[i]*d[i]for i in range(9))
            if n==5:
                assert not dot(a,d) and not dot(b,d)
    return len(L)

ZETA=F(2661593175,19957345954)
ORDER=(0,1,2,3,4)

def coefficient_rows(d):
    f=d['d']
    return [f+[F(0)],[F(0)]+f,d['G'],d['H']]

def fixture(check=False):
    d=data(ZETA,ORDER,F(1),F)
    g=controls(d,F)
    Q=coefficient_rows(d)
    assert det(Q)==g['piv4']==g['gate']==0 and g['piv3']
    assert det([row[:3]for row in Q[:3]])!=0
    a7,a8,c7,c8=[g[k]for k in ('a7','a8','c7','c8')]
    assert a7*a8*(c7-c8)!=0 and d['fv'][3]
    pay(d,g,F)
    if check:
        # An independent coefficient evaluation verifies the exact
        # pivot and the rank-drop zero. The determinant is affine:
        # the z variations of G and H are on the same cardinal line.
        gram=lambda z:det(coefficient_rows(data(F(z),ORDER,F(1),F)))
        slope=gram(1)-gram(0)
        assert slope and gram(2)==gram(0)+2*slope
        assert ZETA==-gram(0)/slope
        assert words(d)==63
        print('Real rational chronology:',*(str(t)for t in d['T']))
        print('True quartic coefficient rank 3; exact fourth scalar free tap:',ZETA)
        print('Actual three-action pivot:',g['piv3'])
        print('Actual two-source ratio gap:',c7-c8)
        print('All 63 original reverse words paid through the indicated order-11 gates')
    return d

if __name__=='__main__':fixture(True)
