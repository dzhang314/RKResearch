"""Actual five-path chronological equations for the active separate endpoint."""
from itertools import combinations
from math import prod

def dot(u,v,z): return sum((a*b for a,b in zip(u,v)),z)
def ev(p,x,z):
    t=z
    for q in p[::-1]: t=t*x+q
    return t
def mul(p,q,z):
    r=[z]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def nodal(nodes,Q):
    p=[Q(1)]
    for x in nodes: p=mul(p,[-x,Q(1)],Q(0))
    return p
def integ(p,Q): return sum((x/(i+1) for i,x in enumerate(p)),Q(0))
def cards(x,Q,G):
    P=[nodal(x[:i]+x[i+1:],Q) for i in range(len(x))]
    out=[]
    for p,u in zip(P,x):
        v=ev(p,u,Q(0)); G(v)
        out.append([q/v for q in p])
    return out
def linterp(x,v,Q,G):
    return [dot(p,v,Q(0)) for p in zip(*cards(x,Q,G))]
def solve(rows,rhs,Q,G):
    a=[list(p)+[v] for p,v in zip(rows,rhs)]
    n=len(a)
    assert all(len(x)==n+1 for x in a)
    for i in range(n):
        j=max(range(i,n),key=lambda j:float(abs(getattr(a[j][i],"value",a[j][i]))))
        a[i],a[j]=a[j],a[i]
        t=a[i][i];G(t)
        a[i]=[x/t for x in a[i]]
        for j in range(i+1,n):
            t=a[j][i]
            a[j]=[y-t*x for x,y in zip(a[i],a[j])]
    v=[]
    for i in range(n-1,-1,-1): v=[a[i][-1]-dot(a[i][i+1:-1],v,Q(0))]+v
    return v

def core(V,Q,Sqrt,G,check=lambda _:None):
    O,Z=Q(1),Q(0)
    xi,au,a,H=V
    sT,tT=Q("0.711036357889"),Q("0.448414238461")
    x,y=Q("0.399014362844"),Q("0.184406200811")
    pre=[Z,O,a,au,sT,tT,H,xi]
    p0=nodal(pre,Q)
    mm=[integ([Z]*j+p0,Q)for j in range(4)]
    P,W=solve([[mm[1],-mm[0]],[mm[2],-mm[1]]],mm[2:],Q,G)
    Disc=P*P-4*W
    rt=Sqrt(Disc)
    l,h=(P-rt)/2,(P+rt)/2
    T=[sT,Z,tT,l,xi,h,H,au,a,O]
    for v,w in combinations(T,2):G(v-w)
    g=[integ(nodal(T[:i]+T[i+1:],Q),Q)for i in range(10)]
    for v in g:G(v)
    mass=[gi/ev(nodal(T[:i]+T[i+1:],Q),t,Z)for i,(gi,t)in enumerate(zip(g,T))]
    for j in range(12):check(dot(mass,[t**j for t in T],Z)-O/(j+1))
    Y=[t/a for t in T[:-1]];s,_,t=Y[:3];u=au/a
    G(u);G(u-1);G(s);G(s-1);G(t-1)
    fs=u*s*s*(2*s-3)/4
    F=[fs*g[0]/v for v in g[:-1]]
    G(fs); G(F[1])
    eta=-Q(2)*(3*u-2)/(3*u)
    de=-u*u/2; fe=-u/4
    allc=[u,O]+Y
    alld=[de]+[Z]*10
    allf=[Z,fe]+F
    fw=[ [v**j for v in allc]for j in (1,2,3)]+[alld,allf]
    feat=fw+[[v**4 for v in allc],[a*b for a,b in zip(allc,allf)],[Z,O]+[Z]*9]
    A=-2*fs/(u*u);B=s*s/2-u*A
    LR=[[A,B]]
    M=[p[:3]for p in (fw[0],fw[1],fw[3])]
    LS=solve(M,[Z,eta*F[1],F[1]],Q,G)
    LR.append(LS)
    Gp=linterp(Y[:2],[(dot(v,fw[2],Z)-y**4/4)/f for v,y,f in zip(LR,Y,F)],Q,G)
    Hp=linterp(Y[:2],[dot(v,allf,Z)/f for v,f in zip(LR,F)],Q,G)
    AR=solve(M,[t*t/2,t**3/3+eta*F[2],F[2]],Q,G)
    from_zero=(F[2]*ev(Hp,t,Z)-dot(AR,allf,Z))/F[1]
    LR.append(AR+[from_zero])
    residual=[dot(AR,fw[2],Z)-t**4/4-F[2]*ev(Gp,t,Z)]
    def tgt(y,f):return [y*y/2,y**3/3+eta*f,y**4/4+ev(Gp,y,Z)*f,f,ev(Hp,y,Z)*f]
    v=solve([r[:5]for r in fw],tgt(Y[3],F[3]),Q,G); LR.append(v)
    isZ=u*u/2-O/4-ev(Gp,O,Z)*fe;G(isZ)
    # Exact size-six/prime-seven cofactor representer for this moving F8.
    om=y**3*(6*y*y-15*x*y+10*x*x)/x**5
    nu=(30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5
    G(om);G(nu)
    C=[x,y,O];mm=[O,om,nu]
    cs=[v/(c*prod((v-w for j,w in enumerate(C)if j!=i),start=O))for i,(v,c)in enumerate(zip(C,mm))]
    tt=T[:-1]
    chi=[sum((r*prod((O-t-v for j,v in enumerate(tt)if j!=i),start=O)
               for t,r in zip(C,cs)),Z)for i in range(9)]
    frame=[[t**k for t in Y]for k in range(3)]+[chi]
    gamma=[v/g[0]for v in g[:-1]]
    nom=lambda y:[y**5/5,Z,Z]
    data=[[gamma[i]*(dot(r,v,Z)-b)for r,b in zip(feat[5:],nom(Y[i]))]for i,v in enumerate(LR)]
    cc=[ solve([[v[i]for v in frame]for i in range(4)],p,Q,G)for p in zip(*data)]
    for i in range(4,9):
        b=tgt(Y[i],F[i])+[v+dot(c,[r[i]for r in frame],Z)/gamma[i]for v,c in zip(nom(Y[i]),cc)]
        n=min(i+2,8)
        lr=solve([r[:n]for r in feat[:n]],b[:n],Q,G)
        residual.extend(dot(r,lr,Z)-t for r,t in zip(feat[n:],b[n:]))
        LR.append(lr)
    assert len(residual)==4
    # Literal signed gauge and strict original reverse rows.
    p=O/(2*u)
    old=[[],[u],[O-p,p],[Z]*3,[u,Z,Z,Z],[O-p,p,Z,Z,Z]]
    b=[O,O,O,-O,-O,-O]+mass
    YY=[Z,u,O,Z,u,O]+Y+[O/a]
    plain=old+[[Y[i]-sum(v,Z)]+v[:2]+[Z]*3+v[2:]+[Z]*(i+2-len(v))for i,v in enumerate(LR)]
    plain.append([O/a]+[Z]*14)
    assert all(j==len(r)for j,r in enumerate(plain))
    L=[v[:]for v in plain]
    for a0,n,m in ((0,3,7),(1,4,13),(2,5,14)):
        for i in range(m+1,16):
            v=L[i][m]*b[n]/b[m]
            L[i][n]+=v;L[i][a0]-=v
            check(L[i][n]/b[n]-L[i][m]/b[m])
            check(L[i][n]+L[i][a0]-plain[i][a0])
    for r,q in zip(L,YY):check(sum(r,Z)-q)
    G(plain[7][6]);G(plain[8][7])
    return residual,dict(T=T,a=a,u=u,L=L,plain=plain,b=b,Y=YY,gamma=gamma,chi=chi,cc=cc,Z=isZ,disc=Disc)
