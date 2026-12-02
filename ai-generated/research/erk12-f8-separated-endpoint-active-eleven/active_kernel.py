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

def core(X,Q,G,check=lambda _:None,base=None):
    O,Z=Q(1),Q(0)
    a,s,t,w=(Q(1,3),Q(81,125),Q(1,2),Q(783,1000))if base is None else base
    x,r,u,m=X
    P=nodal([Z,O,s,t,w,x,r,u,m,a],Q)
    den=integ(P,Q); G(den)
    z=integ([Z]+P,Q)/den
    TT=[Z,s,t,w,x,u,m,z,r,a,O]
    for i,j in combinations(TT,2):G(i-j)
    g=[integ(nodal(TT[:i]+TT[i+1:],Q),Q)for i in range(len(TT))]
    for b in g:G(b)
    mass=[b/ev(nodal(TT[:i]+TT[i+1:],Q),t,Z)for i,(b,t)in enumerate(zip(g,TT))]
    for k in range(12):check(dot(mass,[y**k for y in TT],Z)-O/(k+1))
    Y=[b/a for b in TT[:-1]]
    _,s,t,w=Y[:4]
    ds=s*(2*s-3)/2
    for v in (s,s-1,t,t-1,w,ds):G(v)
    d=[ds*g[1]/b for b in g[:-1]]
    d0=d[0];G(d0)
    fo=lambda y,d:(y-1)*d/2
    eo=lambda y,d:(1-y/3)*d
    rev=[[-d0,d0]]
    xe=3*s*(s-1)/2
    ue=s*s*(s-1)/(2*d0)
    rev.append([s-xe-ue,xe,ue])
    tz=t*(t*(2*t-3)-2*d[2])/(6*s*(s-1))
    tx=t*t/2+d[2]-s*tz
    tu=(fo(t,d[2])+tx/2-tz*d[1])/d0
    rev.append([t-tx-tu-tz,tx,tu,tz])
    GP=linterp(Y[:3],[O,(xe-s**4/4)/d[1],(tx+s**3*tz-t**4/4)/d[2]],Q,G)
    HP=linterp(Y[:3],[-O/2,-xe/(2*d[1]),(-tx/2+s*d[1]*tz)/d[2]],Q,G)
    v=solve([[c**j for c in (O,s,t)]for j in (1,2,3)],
            [w*w/2+d[3],w**3/3+eo(w,d[3]),w**4/4+d[3]*ev(GP,w,Z)],Q,G)
    wx,ws,wt=v
    wu=(fo(w,d[3])+wx/2-ws*d[1]-wt*d[2])/d0
    rev.append([w-sum(v,Z)-wu,wx,wu,ws,wt])
    residual=[-wx/2+s*d[1]*ws+t*d[2]*wt-ev(HP,w,Z)*d[3]]
    # Actual nonconstant frame on old Euler + all active scalars.
    CY=[O]+Y; DY=[-O/2]+d; Zold=[O]+[Z]*10
    pure=[ [c**j for c in CY] for j in (1,2,3)]
    pre=pure+[DY,[c*v for c,v in zip(CY,DY)]]+[[c**4 for c in CY],[c*c*v for c,v in zip(CY,DY)],Zold]
    # Zold is true original quartic: after paid lower gates, (g-GP*d)
    # is zero on the scalars and equal to this guarded scalar at old Euler.
    Zread=ev(GP,O,Z)/2-O/4; G(Zread)
    def target(y,d):
        return [y*y/2+d,y**3/3+eo(y,d),y**4/4+d*ev(GP,y,Z),fo(y,d),d*ev(HP,y,Z)]
    i=4
    v=solve([row[:i+1] for row in pre[:i+1]],target(Y[i],d[i]),Q,G)
    rev.append([Y[i]-sum(v,Z)]+v+[Z]*(i+1-len(v)))
    # Genuine source contrast, actual interleaved use of continuum T=0.
    Xc=[Q(1,2),Q(3,4),O]
    mc=[O,Q(27,8),-Q(28)]
    sigma=[x/(a*prod((x-y for j,y in enumerate(Xc) if i!=j),start=O))for i,(x,a)in enumerate(zip(Xc,mc))]
    T=TT[:-1]; chi=[]
    for i in range(len(T)):
        chi.append(sum((b*prod((O-x-W for j,W in enumerate(T) if i!=j),start=O)
                         for b,x in zip(sigma,Xc)),Z))
    gamma=[b/g[0] for b in g[:-1]]
    nom=lambda y:[y**5/5,Z,Z]
    frame=[[y**j for y in Y] for j in range(4)]+[chi]
    col=[]
    for i in range(5):
        ci=[gamma[i]*(dot(p,rev[i][1:],Z)-b)for p,b in zip(pre[5:],nom(Y[i]))]
        col.append(ci)
    qcoeffs=[solve([list(p) for p in zip(*(row[:5]for row in frame))],b,Q,G)for b in zip(*col)]
    for i in range(5,10):
        ar=[row[i] for row in frame]
        b=target(Y[i],d[i])+[p+dot(ar,q,Z)/gamma[i]for p,q in zip(nom(Y[i]),qcoeffs)]
        n=min(8,i+1)
        v=solve([r[:n]for r in pre[:n]],b[:n],Q,G)
        residual += [dot(r,v,Z)-v0 for r,v0 in zip(pre[n:],b[n:])]
        rev.append([Y[i]-sum(v,Z)]+v+[Z]*(i+1-len(v)))
    assert len(residual)==4
    # The two first old mirrors are identical raw receiving histories. The signed
    # gauge transports the genuine nonzero column from the separate scalar origin.
    Yall=[Z,O,Z,O]+Y+[O/a]
    wa=[O,O,-O,-O]+mass
    raw=[[],[O],[Z,Z],[O,Z,Z]]
    plain=[list(v)for v in raw]
    for i,v in enumerate(rev):
        row=v[:2]+[Z,Z]+v[2:]
        plain.append(list(row))
        if i:
            shift=wa[2]*row[4]/wa[4]
            row[2]+=shift; row[0]-=shift
            check(row[2]/wa[2]-row[4]/wa[4])
            check(row[0]+row[2]-plain[-1][0])
        raw.append(row)
    raw.append([O/a]+[Z]*(len(raw)-1));plain.append(list(raw[-1]))
    for j,(row,y)in enumerate(zip(raw,Yall)):
        assert len(row)==j
        check(sum(row,Z)-y)
    G(raw[5][4]);G(d0)
    return residual,dict(a=a,T=TT,g=g,b=wa,L=raw,plain=plain,Y=Yall,d=d,GP=GP,HP=HP,
                         gamma=gamma,chi=chi,Zread=Zread,pre=pre,qcoeffs=qcoeffs)
