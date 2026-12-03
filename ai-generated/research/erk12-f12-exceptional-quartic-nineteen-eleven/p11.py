"""Two true raw compatibility residuals for a full sufficient ordinary order-eleven payment."""
import anchor11
from geometry import *
def div(p,q):
    p=p[:];z=q[-1]*0
    r=[z]*(len(p)-len(q)+1)
    while len(p)>=len(q):
        i=len(p)-len(q);r[i]=p[-1]/q[-1]
        for j,v in enumerate(q):p[i+j]-=v*r[i]
        p.pop()
    return r,p


def linear(A,B,zero):
    M=[list(row)+[rhs]for row,rhs in zip(A,B,strict=True)]
    ds=[]
    def mag(v):
        if hasattr(v,"d"):return abs(v.x).lower()
        if hasattr(v,"lower"):return abs(v).lower()
        return abs(v)
    n=len(M)
    for j in range(n):
        k=max(range(j,n),key=lambda i:mag(M[i][j]))
        M[j],M[k]=M[k],M[j]
        p=M[j][j]
        assert mag(p)>0,(j,p)
        ds.append(p)
        for i in range(j+1,n):
            v=M[i][j]/p
            for l in range(j+1,n+1):M[i][l]-=v*M[j][l]
    out=[zero]*n
    for i in range(n-1,-1,-1):out[i]=(M[i][n]-sum(M[i][j]*out[j]for j in range(i+1,n)))/M[i][i]
    return out,ds

def setup(B,D,Q):
    # b,d are the two final off-unit physical donors, not sorted abscissae.
    O=B*0+1;Z=B*0;T=[O,-O];E=mul(T,Q)
    tB,tD=1-B,1-D
    ch=-tD*tD/(2*val(E,D))
    eQ=sc(E,ch)
    eB,eD=[val(eQ,v)for v in (B,D)]
    mdB=(tB*tB/2+eB)/tD
    rhoD=2*tD/3
    rr=(tD*tD*mdB-tB**3/3)/eB
    r1=(rr-rhoD)/(B-D)
    s1=eD*mdB/(eB*(B-D))
    R=[rhoD-D*r1,r1];S=[-D*s1,s1]
    a1=(val(Q,B)-val(Q,D))/(tB-tD);a0=val(Q,D)-a1*tD
    p=add(sc(add(sc(mul(T,T),O/2),eQ),ch*a0),sc(add(sc(mul(T,mul(T,T)),O/3),mul(R,eQ)),ch*a1))
    p=add(p,sc(mul(S,eQ),-O))
    red,rr=div(p,poly([B,D],O))
    return p,red,rr,eQ,R,S,mdB,ch

def raw_poly(A,B,D,Q,J):
    O=D*0+1
    cc=[A,B,D]
    V=[[O,c,val(J,c)/val(Q,c)]for c in cc]
    q=solve3(V,[-c*c for c in cc])
    R6=add(mul(Q,[q[0],q[1],O]),sc(J,q[2]))
    P,E=div(R6,poly(cc,O))
    return P,E,q,R6

def columns(raw,Q,L,Lh,K6,eps,emit=False):
    O=raw[-1];Z=O*0;B,D=raw[4:6]
    p,red,rr,eQ,R,S,mdB,ch=setup(B,D,Q)
    T=[1-x for x in raw];e=[val(eQ,c)for c in raw[:-1]]+[Z]
    # A terminal node always remains the seventh raw clock.
    vs=[T[i]**2/2+e[i]for i in range(6)]
    ws=[T[i]**3/3+val(R,raw[i])*e[i]for i in range(6)]
    zs=[val(S,raw[i])*e[i]for i in range(6)]
    M=[[Z]*7 for _ in range(7)]
    M[5][4]=mdB
    kk=[4,5]
    t,z=linear([[T[i]**j for i in kk]for j in (1,2)],[vs[3],ws[3]],Z)
    for j,s in zip(kk,t,strict=True):M[j][3]=s
    g3=dot([e[i]for i in kk],t)-zs[3]
    kk=[3,4,5]
    sol,k0=linear([[T[i]for i in kk],[T[i]**2 for i in kk],[e[i]for i in kk]], [vs[2],ws[2],zs[2]],Z)
    for j,s in zip(kk,sol,strict=True):M[j][2]=s
    card=[cardinal(raw,i,O)for i in range(7)]
    B4=add(K6,sc([Z]+[-O/132,5*O/33,-10*O/11,25*O/11,-5*O/2,O],-O))
    UU=[[I(mul(P,V),O)for P in card[:6]]for V in (B4,L)]
    Qe=UU
    d3=[sum(T[j]**3*M[j][i]for j in range(i+1,6))-T[i]**4/4 for i in range(6)]
    ec=[sum(e[j]*raw[j]*M[j][i]for j in range(i+1,6))for i in range(6)]
    A2=[v[:2] for v in UU]
    D0,p0=linear(A2,[-dot(u[2:],d3[2:])for u in UU],Z)
    E0,p1=linear(A2,[-dot(u[2:],ec[2:])for u in UU],Z)
    def coeff(kk):
        return [[T[i]for i in kk],[T[i]**2 for i in kk],[e[i]for i in kk],
                [T[i]**3 for i in kk],[e[i]*raw[i]for i in kk]]
    k1=[2,3,4,5];a1=coeff(k1);y1=[vs[1],ws[1],zs[1],D0[1]+T[1]**4/4,E0[1]]
    sol,p1a=linear(a1[:4],y1[:4],Z)
    for j,s in zip(k1,sol,strict=True):M[j][1]=s
    g4=dot(a1[4],sol)-E0[1]
    k2=[1,2,3,4,5];a2=coeff(k2); y2=[vs[0],ws[0],zs[0],D0[0]+T[0]**4/4,E0[0]]
    sol,p2a=linear(a2,y2,Z)
    for j,s in zip(k2,sol,strict=True):M[j][0]=s
    for i in range(6):M[6][i]=T[i]-sum(M[j][i]for j in range(i+1,6))
    return [g3,g4],dict(M=M,T=T,e=e,card=card,Chi=ch,UU=UU,etaR=R,etaN=S,guard=[*z,*k0,*p0,*p1,*p1a,*p2a])
