"""Actual real two-mode interleaved starter and exact four projected fifth debts."""
from arbnum import Ball as Q
from flint import arb,ctx
from fractions import Fraction as F
from itertools import product,combinations
from model import solve,dot,ev,I,cardinal
from scalar_exact import core,quad_q
from living_prefix import initial,poly
ctx.prec=720
Z,O=Q(0),Q(1)
Y0,g0,lam=core(F(-3,7),F(2),F(11,7),F(3,4))
Q0=F('0.42292074399812701332358324990419688709269295695446918862231333248373230727185460123156067155485468115428140622615471507630026595268')
QQ=F(1,10**118)
Z0=list(map(F,[
 '0.18471740521735002430284058256482367833546083446794135370544175335470534585403330301707945485280006136618757763657082514585779808383',
 '0.70154023699247225121918618749244632045572166931166699955807037400917021209261867950048470794716627156695702898904987557074998577551',
 '0.9185744908049762865655910203847262383491260269039422738524779738589751039757136726164838692603180188964589041465173818923478459']))
ZZ=F(1,10**108)
reg=[0,1,2,3,5,6,7,8]

def enclosing(c,h):
    return Q(Q(c).v+arb(0,Q(h).v.upper()))

def geometry(report=True):
    M,D=quad_q(Y0,g0)
    FF=[p for p,e in D.factor()[1]if p.degree()==12 and e==1]; assert len(FF)==1
    p=FF[0]
    v=lambda p,x:ev(list(map(Q,p.coeffs())),x)
    l=v(p,Q(Q0-QQ));r=v(p,Q(Q0+QQ))
    assert l*r<0
    q=enclosing(Q0,QQ)
    assert abs(q)>Q(F(2,5)) and q<Q(F(43,100))
    C=[[v(p,q)for p in row]for row in M]
    inds=(0,2,3)
    P=solve([C[i][:3]for i in inds],[-C[i][3]for i in inds])+[O]
    assert all(not dot(P,x)for x in C)
    zz=[]
    for c in Z0:
        a,b=ev(P,Q(c-ZZ)),ev(P,Q(c+ZZ))
        assert a*b<0
        zz.append(enclosing(c,ZZ))
    rho=2*(1-q);k=1-rho
    T=[q*Q(y)for y in Y0]+[q,Z]+zz+[k,O]
    assert all(abs(b-a)>Q(F(1,40))for a,b in combinations(T,2))
    g,weights=cardinal(T); gg=g[0];g=[x/gg for x in g]
    assert all(abs(a)>Q(F(1,300))and abs(a)<Q(F(2,5)) for a in weights)
    assert g[:4]==list(map(Q,g0))
    assert all(dot(weights,[t**i for t in T])==O/(i+1)for i in range(12))
    if report:
        print('Actual degree-12 common scalar determinant has opposite endpoint signs at radius 1e-118; three separated real cubic roots from original monic cubic')
        print('Actual degree-eleven rule via true cardinal determinant, all 12 moment and first four normalized-mass checks; gaps>.025, .00333<|weights|<.4')
    return T,g,weights,q,rho

def base(report=True):
    T,g,m,q,rho=geometry(report)
    Y=[x/q for x in T]
    RR,P,F4,qw,piv=initial(Y0,g0,lam)
    if report:
        print('Original rational first four rows pay cubic and all quartic features; actual q sees all four nonzero taps and its causal 5×4 rank is four')
        assert all(x!=0 for x in qw) and max(map(abs,qw))<5
    pE,pF,pG,p0,p1=map(lambda p:list(map(Q,p)),P)
    RR=[list(map(Q,row))for row in RR]
    M=[list(map(Q,p))for p in F4]
    for i in (5,6,7,8):
        y,gi=Y[i],g[i]
        total=-2*ev(pF,y)/gi
        r=solve(M,[y*y/2-total,y**3/3+ev(pE,y)/gi-total,
                   y**4/4+ev(pG,y)/gi-total,(ev(p1,y)-ev(p0,y))/gi])
        b=ev(p0,y)/gi-dot(r,[O/z for z in g[:4]])
        RR.append([y-total-sum(r),total-b,Z,Z]+r+[b]+[Z]*(i-5))
        assert len(RR[-1])==i+4
    RR.extend([[Y[i]]+[Z]*(i+3)for i in (9,10)])
    assert [len(x)for x in RR]==list(range(15))
    return dict(T=T,Y=Y,q=q,k=T[-2],rho=rho,g=g,mass=m,R=RR,feat=M)

def pay(data,report=True):
    T,Y,g,m,q,rho,L,M=(data[z]for z in ('T','Y','g','mass','q','rho','R','feat'))
    V0=[Z,O,Z,O]+Y
    V1=[Z]*15;V1[8]=O
    for i in reg:
        V1[i+4]=Y[i]**2/g[i]
    V=[list(x**4 for x in V0),V1]
    K=lambda x:x*(x-rho)*(2*x-rho)
    a=[m[i]*K(1-t)for i,t in enumerate(T)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    rhs=[[sum(a[i]*c[i]**k*(dot(L[i+4],v)-(Y[i]**5/5 if j==0 else Z))
                    for i in reg)for j,v in enumerate(V)]for k in (0,1)]
    # Two actual old-balanced null actions: the active zero and first
    # unanchored nonzero regular added to the four earlier regulars.
    D=[]
    for i in (5,6):
        y,gi=Y[i],g[i]
        z=solve(M,[-y,-y*y,-y**3,-(y-1)/gi])
        coeff={j:x for j,x in enumerate(z)}
        coeff[i]=O
        qtap=-sum(x/g[j]for j,x in coeff.items())
        act=[sum(x*V[j][l+4]for l,x in coeff.items())+(qtap if j==1 else Z)
            for j in range(2)]
        D.append((coeff,qtap,act))
    B=[x[2]for x in D]
    det=B[0][0]*B[1][1]-B[0][1]*B[1][0]
    assert abs(det)>Q(F(1,100))
    assert abs(a[7])>Q(F(1,100)) and abs(a[8])>Q(F(9,1000)) and abs(c[7]-c[8])>Q(F(1,10))
    d=[x-c[8]*y for x,y in zip(rhs[1],rhs[0])]
    x=solve([[a[7]*(c[7]-c[8])*v[j]for v in B]for j in range(2)],[-v for v in d])
    z=[-v-a[7]*dot(x,[w[j]for w in B])for j,v in enumerate(rhs[0])]
    y=solve([[a[8]*v[j]for v in B]for j in range(2)],z)
    for j,xy in ((7,x),(8,y)):
        row=L[j+4]
        for k,(coef,qtap,_)in zip(xy,D,strict=True):
            for i,z in coef.items():
                row[i+4]+=k*z
            row[8]+=k*qtap
            row[1]-=k*qtap
            row[0]-=k*sum(coef.values())
    if report:
        print('Two real old-balanced null directions, two independent actual Y^4/R2 actions, four exact fifth payments from last two regulars')
        print('Literal action determinant:',det.v.str(18,radius=True))
    return data

def words(data,paid,report=True):
    T,Y,g,m,rho,L=(data[z]for z in ('T','Y','g','mass','rho','R'))
    h=lambda x:x*(x-rho)*(2*x-rho)
    a=[m[i]*h(1-t)for i,t in enumerate(T)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    Yraw=[Z,O,Z,O]+Y
    W={():([O]*15,[O])}
    for n in range(1,6):
        for w in product('LY',repeat=n):
            V,P=W[w[1:]]
            A,B=([dot(r,V)for r in L],I(P))if w[0]=='L'else ([x*y for x,y in zip(Yraw,V,strict=True)],[Z]+P)
            W[w]=A,B
            assert A[:2]==A[2:4]
            v=[A[j+4]-ev(B,y)for j,y in enumerate(Y)]
            if n==1:
                assert all(not x for x in v)
            if n in (2,3,4):
                p=poly(Y[:n-1],[g[i]*v[i] for i in range(n-1)])
                assert all(g[i]*v[i]==ev(p,Y[i]) for i in reg)
                assert A[8]-A[1]==ev(p,O) # q vs actual older Euler
            if n==5 and paid:
                assert not dot(v,a)
                assert not dot(v,[x*y for x,y in zip(a,c,strict=True)])
    assert paid and len(W)==63 or not paid
    dd=[u-y*y/2 for u,y in zip(W[('L','Y')][0],Yraw,strict=True)]
    assert dd[8]==dd[1] and dd[1]==-O/2
    if report:
        print('All 31 original lower words including actual old q difference; all 32 original fifth H6 payments for both source rows enclose zero')

if __name__=='__main__':
    data=pay(base(True),True)
    words(data,True)
