"""True order-eleven penultimate bad-x column circuit, not a fitted moment model."""
from itertools import permutations

def system(O,Z,old,L,derived,params,nz=lambda v:v):
    a,b,d,c0,c1,r=params
    z=old[3]
    c=[a,b,d,c0,c1,z,O]
    t=[O-x for x in c]
    def dot(x,y):return sum((a*b for a,b in zip(x,y)),Z)
    def poly(ss):
        p=[O]
        for v in ss:
            p=[-v*a+b for a,b in zip(p+[Z],[Z]+p,strict=True)]
        return p
    def mul(p,q):
        r=[Z]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):r[i+j]+=x*y
        return r
    def ev(p,c0):
        g=Z
        for y in reversed(p):g=g*c0+y
        return g
    def integ(p,c0=O):
        g=Z
        for j in range(len(p)-1,-1,-1):g=g*c0+p[j]/(j+1)
        return c0*g
    def cards(site):
        out=[]
        for i,k in enumerate(site):
            f=poly([q for j,q in enumerate(site)if j!=i])
            iv=O/nz(ev(f,k));out.append([iv*x for x in f])
        return out
    def det(A):
        n=len(A);t=Z
        for p in permutations(range(n)):
            a=-O if sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))%2 else O
            for i in range(n):a*=A[i][p[i]]
            t+=a
        return t
    guards=[]
    def lin(A,b):
        d=nz(det(A));guards.append(d);n=len(A)
        return [det([[b[i]if j==k else A[i][j]for j in range(n)]for i in range(n)])/d for k in range(n)]
    scalar=old+c[:5]+[O]
    masses=[integ(p)for p in cards(scalar)]
    K6=poly(old)
    kw=[masses[6+i]*ev(K6,c[i])for i in range(5)]+[Z,masses[11]*ev(K6,O)]
    ee=-t[5]**2/2
    m54=(t[4]**2/2+r)/nz(t[5])
    A4=(t[5]**2*m54-t[4]**3/3)/nz(r); A5=2*t[5]/3
    B4=ee*m54/nz(r)
    rat=[(v-c[5])/nz(c[4]-c[5])for v in c]
    aa=[A5+(A4-A5)*q for q in rat];bb=[B4*q for q in rat]
    s45=[[t[4],t[5]],[t[4]**2,t[5]**2]]
    q0=lin(s45,[t[3]**2/2,t[3]**3/3]);q1=lin(s45,[O,aa[3]])
    live=nz(dot([r,ee],q1)-bb[3])
    e3=-dot([r,ee],q0)/live
    sans=[e3,r,ee,Z]
    e=lin([[kw[i]*c[i]**j for i in range(3)]for j in range(3)],
          [-dot([kw[i]*c[i]**j for i in range(3,7)],sans)for j in range(3)])+sans
    cps=cards(c);nu=[p[6]for p in cps]
    m=[integ(mul(p,L[0]))for p in cps]
    dA=nz(dot(e,nu));ax=-dot(e,m)/dA
    w=[x+ax*y for x,y in zip(m,nu,strict=True)]
    w1=dot([e[i]*c[i]for i in range(7)],w);w2=dot([e[i]*c[i]**2 for i in range(7)],w)

    # Lower-span and direct high mass actuators.
    star=derived["star"]
    mS=[integ(mul(p,star))for p in cps]
    aS=-dot(e,mS)/dA
    ws=[v+aS*u for v,u in zip(mS,nu,strict=True)]
    wx=[(q-derived["k"]*v)/nz(derived["l"])for q,v in zip(ws,w,strict=True)]
    baseH=[integ(mul(p,L[2]))for p in cps]
    qA=[[dot([e[i]*c[i]**j for i in range(7)],q)for q in (nu,[c[i]*nu[i]for i in range(7)])]for j in range(2)]
    ah,bh=lin(qA,[-dot([e[i]*c[i]**j for i in range(7)],baseH)for j in range(2)])
    wh=[x+(ah+bh*c[i])*nu[i]for i,x in enumerate(baseH)]

    M=[[Z]*7 for _ in range(7)]
    M[5][4]=m54
    m3=[u+v*e3 for u,v in zip(q0,q1,strict=True)]
    M[4][3],M[5][3]=m3
    sa=[t[i]**2/2+e[i]for i in range(7)]
    sb=[t[i]**3/3+aa[i]*e[i]for i in range(7)]
    se=[bb[i]*e[i]for i in range(7)]
    T3=[v**3 for v in t];eT=[v*q for v,q in zip(e,t,strict=True)]
    def cols(kk,rows):return [[rr[i]for i in kk]for rr in rows]
    for i,u in zip((3,4,5),lin(cols((3,4,5),(t,[v*v for v in t],e)),[sa[2],sb[2],se[2]]),strict=True):M[i][2]=u
    UU=[kw,w]
    D3=[dot(T3,q)-t[i]**4/4 for i,q in enumerate(zip(*M,strict=True))]
    et=[dot(eT,q)for q in zip(*M,strict=True)]
    B=[q[:2]for q in UU]
    p3=lin(B,[-dot(q[2:],D3[2:])for q in UU])
    pe=lin(B,[-dot(q[2:],et[2:])for q in UU])
    allRows=(t,[v*v for v in t],e,T3,eT)
    # In physical column 1 the actual last two paired values have only four receivers.
    k1=(2,3,4,5)
    sol=lin(cols(k1,allRows[:4]),[sa[1],sb[1],se[1],p3[1]+t[1]**4/4])
    for i,u in zip(k1,sol,strict=True):M[i][1]=u
    g4=dot([eT[i]for i in k1],sol)-pe[1]
    k0=(1,2,3,4,5)
    for i,u in zip(k0,lin(cols(k0,allRows),[sa[0],sb[0],se[0],p3[0]+t[0]**4/4,pe[0]]),strict=True):M[i][0]=u
    for i in range(6):M[6][i]=t[i]-sum((M[j][i]for j in range(i+1,6)),Z)
    return [w1,w2,g4],dict(c=c,scalar=scalar,masses=masses,cap=live,e=e,t=t,M=M,kw=kw,payout=[w,wx,wh],
                           oldpayout=ws,eTop=dA,guards=guards,aa=aa,bb=bb,integ=integ,dot=dot,K6=K6,poly=poly,ev=ev)

def guarded_system(O,Z,old,L,derived,params,nz=lambda v:v):
    """Fix a true regular linear component separated from both exact collapse modes."""
    q=list(params)
    t5=O-old[3];t4=O-q[4];aa=q[5]
    bb=-O/2-aa/nz(t5)
    q[5]=t4*(aa+bb*t4)
    ans,D=system(O,Z,old,L,derived,q,nz)
    D.update(guard_a=aa,guard_b=bb)
    return ans,D
