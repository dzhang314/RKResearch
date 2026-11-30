"""Outward paid head from the two explicit quadratics and a uniform scale screen."""
from circuit import D,P,B,X,I,Z,fit,guard,hull,mat,moment,nz,prod,rat,early
from chart import qb,dp
from types import SimpleNamespace


def scaled(k,L,a,b):
    z=-k*(1+k)/(1-4*k+k*k)
    U=[I,k,z]
    H=[I,-k**3*(2-k)/(1-2*k),
       -k**3*(1+k)**2*(2-k)*(5-14*k+5*k*k)/(1-4*k+k*k)**4]
    K=X*hull(U)
    p0=X*fit(U,[h/u for h,u in zip(H,U)])
    q0=fit(U[:2],[p0.J()(t)/h for t,h in zip(U[:2],H[:2])])
    q1=fit(U[:2],[K.J()(t)/h for t,h in zip(U[:2],H[:2])])
    qa=-K(L)*q1(L)
    bb=K.J()(L)-p0(L)*q1(L)-K(L)*q0(L)
    qc=p0.J()(L)-p0(L)*q0(L)
    e=qb(qa,bb,qc,a)
    guard(2*qa*e+bb)
    assert 0 in (qa*e*e+bb*e+qc).v
    p=p0+K*e
    V=q0+q1*e
    H.append(p(L))
    U.append(L)
    W=fit(U,[(X*p).J()(t)/h for t,h in zip(U,H)])
    M=(X-L)*K
    a0=(p.J()-p*V).quo(M,True).cut(0)[0]
    guard(a0)
    AA=X*V-W
    BB=((X*p).J()-p*W).quo(M,True)-X*a0
    F=(a0*AA+BB*V).cut(3).quo(X,True).cut(2)
    t=qb(F[2],F[1],F[0],b)
    guard(F.der()(t))
    guard(t*AA(t)*M(t))
    r=1/t
    u=k*r
    v=L*r
    hr=r**3/(36*(r-1))
    eps=e*hr/r**4
    return r,u,v,eps,t


def literal(h):
    aa=h.nodes[1:]
    phi=h.amps[1:]
    Y=[Z,I,*aa,I]
    G=[Z,rat(1,6),Z,Z,Z,Z,rat(-1,6)]
    H=[Z,Z,*phi,2*h.amps[0]]
    rows=[[Z],[I/2,I/2]]
    columns=[[t**j for t in Y]for j in range(6)]+[G,H,[t*v for t,v in zip(Y,H)]]
    def cmds(t,g,v):
        return [t,t*t/2,t**3/3+g,t**4/4+rat(3,2)*g+h.la*v,
                t**5/5+rat(9,5)*g+h.P(t)*v,t**6/6+2*g+h.C(t)*v,
                g/2+v,h.Q(t)*v,h.R(t)*v]
    for k in range(2,7):
        tar=cmds(Y[k],G[k],H[k])
        indices=list(range(k+1)) if k<=4 else list(range(k))+[6]
        A=[[u for u in columns[j][:k+1]] for j in indices]
        from circuit import solve
        rows.append(solve(A,[tar[j]for j in indices]))
    for row,t,g,v in zip(rows,Y,G,H):
        assert all(0 in (dp(row,c)-q).v for c,q in zip(columns,cmds(t,g,v)))
    return SimpleNamespace(Y=Y,G=G,H=H,rows=rows,cmds=cmds)


def next_contact(h,y,s):
    p0,p1=h.p0,h.p1
    Q0=h.Q+h.kap-h.T(p0)
    Q1=h.R+h.kap-h.T(p1)
    q0,q1=Q0(y),Q1(y)
    b0,b1=p0.J()(y),p1.J()(y)
    e0,e1=p0(y),p1(y)
    # actual eighth surplus V0 E1 - V1 E0 in the self height
    a=y*q0-q1
    b=-q0*e1-y*b0+q1*e0+b1
    c=b0*e1-b1*e0
    hh=qb(a,b,c,s)
    guard(hh*(hh-e0))
    assert 0 in (a*hh*hh+b*hh+c).v
    lit=literal(h)
    diag=(hh*q0-b0)/(hh-e0)
    X0=lit.Y
    F=[[v**j for v in X0]for j in range(6)]+[lit.G]
    cmd=lit.cmds(y,Z,hh)
    from circuit import solve
    row=solve(F,[v-diag*t for v,t in zip(cmd[:7],[y**j for j in range(6)]+[Z])])+[diag]
    Y,G,H=lit.Y+[y],lit.G+[Z],lit.H+[hh]
    C=[[t**i for t in Y]for i in range(6)]+[G,H,[v*t for v,t in zip(H,Y)]]
    assert all(0 in (dp(row,col)-v).v for col,v in zip(C,cmd))
    return hh


def high(h,y,h8):
    labs=h.nodes+[y]
    heights=h.amps+[h8]
    p=X*fit(labs,[h/t for h,t in zip(heights,labs)])
    M=X*hull(labs)
    n=p[6]
    m=(p[5]-n*M[6])/n
    T=X-m
    f=(n*M-T*p).cut(5)
    C=(h.R-m*h.Q+h.kap*(1-m)+h.T(f)).cut(3)
    L=(f*C-T*f.J()).quo(M,True).cut(1)
    t=-L[0]/(f[5]*C[3])
    H=-f(t)/(t-m)
    guard(t*M(t)*H)
    return labs+[t],heights+[H]


def resultant(f,n,g,m):
    F=[f[j].v for j in range(n,-1,-1)]
    G=[g[j].v for j in range(m,-1,-1)]
    rows=[]
    for p,k in [(F,m),(G,n)]:
        rows+=[[B(0)]*i+p+[B(0)]*(k-i-1)for i in range(k)]
    return mat(rows).det()


def screen(labels,amps):
    # Exact a=2,s=1/3 old geometry; only eta is left to vary here.
    W=X*hull([I,rat(1,3),rat(2,3)])
    wt=[moment(W*X**i)for i in range(10)]
    Gm=[[wt[i+j] for j in range(3)]for i in range(3)]
    ell=[t/(h*prod(t-q for j,q in enumerate(labels) if j!=i))
         for i,(t,h) in enumerate(zip(labels,amps))]
    m=[dp(ell,[v**j for v in labels])for j in range(8)]
    from circuit import solve
    residual=[]
    for k in range(3,8):
        b=solve(Gm,wt[k:k+3])
        p=P([-b[j]*m[j]for j in range(3)]+[Z]*(k-3)+[m[k]])
        residual.append(p)
    return resultant(residual[0],3,residual[1],4)


if __name__=="__main__":
    r,u,v,e,_=scaled(rat(2,5),rat(15,8),1,-1)
    assert B(".48")<r.v<B(".52")
    h=early(r,u,v,e)
    assert 0 in h.E.v and 0 in h.S.v
    print("concrete moving head from explicit (k,L)=(2/5,15/8); r:", r.v.str(12))
    for sg in (-1,1):
        w=rat(4,9)
        hw=next_contact(h,w,sg)
        labs,amps=high(h,w,hw)
        print("eighth height, forced regular ninth, strict scale resultant:",
              hw.v.str(12),labs[-1].v.str(12),nz(screen(labs,amps)).str(11))
