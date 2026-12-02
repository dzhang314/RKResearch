"""True highest quadratic and chronological r payments via monic Q3."""
from math import prod

def ar(Q):
    o,z=Q(1),Q(0)
    def mul(a,b):
        c=[z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
        return c
    def lin(a,b,s=o):
        return [(a[j]if j<len(a)else z)+s*(b[j]if j<len(b)else z)for j in range(max(len(a),len(b)))]
    def nod(ys):
        a=[o]
        for y in ys:a=mul(a,[-y,o])
        return a
    def ev(a,x):
        y=z
        for c in reversed(a):y=y*x+c
        return y
    def ip(a):
        return [z]+[x/(j+1)for j,x in enumerate(a)]
    def J(a,k=0):return sum(v/(i+k+1)for i,v in enumerate(a))
    def divat(a,x):
        b=list(a[1:])
        for j in range(len(b)-2,-1,-1):b[j]=b[j]+x*b[j+1]
        return b
    return mul,lin,nod,ev,ip,J,divat

def structure(p,u,Q):
    mul,lin,nod,ev,ip,J,dv=ar(Q)
    o,z=Q(1),Q(0)
    s,tau,a=Q(1,2),o/p,Q(1,4)
    K=3*(1-p*s)
    Y=[o,s,u]
    C=[nod(x for j,x in enumerate(Y)if i!=j)for i in range(3)]
    dyn=nod(Y)
    ds=[-Q(1,24),Q(1,96),-(1-p*u)*u*u*(u-1)/(4*K)]
    vv=[(1-p*y)/d for y,d in zip(Y,ds)]
    N=nod([z,*Y])
    D2=mul([z,-o,o],[z,-o,o])
    Hd=mul([z,o],sum_poly([[(d/(y*ev(c,y)))*v for v in c]for y,d,c in zip(Y,ds,C)],lin))
    q=[N,D2,Hd]
    jq=[ip(f)for f in q]
    vqp=[[g*ev(f,y)for g,y in zip(vv,Y)]for f in jq]
    S=[sum_poly([[g*v/ev(c,y)for v in c]for g,y,c in zip(v,Y,C)],lin)for v in vqp]
    E=[sum(g/((tau-y)*ev(c,y))for g,y,c in zip(v,Y,C))+f[3]*K/((tau-s)*(tau-u))for v,f in zip(vqp,q)]
    cross=[lin([x*v for v in f],[y*v for v in g],-o)for x,f,y,g in [(E[2],S[1],E[1],S[2]),(E[0],S[2],E[2],S[0]),(E[1],S[0],E[0],S[1])]]
    d=sum_poly([mul(a,b)for a,b in zip(jq,cross)],lin)
    for k in [z,z,*Y]:d=dv(d,k)
    return d,E,S,q,jq,vv

def sum_poly(xs,lin):
    a=[]
    for x in xs:a=lin(a,x)
    return a

def mesh(p,u,t,r,Q,pivot=None,full=False):
    mul,lin,nod,ev,ip,J,dv=ar(Q)
    o,z=Q(1),Q(0)
    s=Q(1,2);sp=p*s;up=p*u;tp=p*t;ap=p/4
    K=3*(1-sp)
    d,E,S,q,jq,vs=structure(p,u,Q)
    if pivot is None:pivot=(0,1)
    a,b=pivot
    X=[ev(f,t)for f in jq]
    R=[ev(f,t)for f in S]
    det=E[b]*X[a]-E[a]*X[b]
    vt=(E[b]*R[a]-E[a]*R[b])/det
    tt=(X[b]*R[a]-X[a]*R[b])/det
    Y=[p,sp,up,tp,r,ap,z,o]
    n8=nod(Y)
    cf=[nod(v for j,v in enumerate(Y)if i!=j)for i in range(4)]
    MR=[[],[],[]]
    D=lambda y:y*(y-1)
    B=lambda p,s,x:p*(x-Q(1,2))/(1-Q(1,2))+s*(x-1)/(Q(1,2)-1)
    for j in range(4):
        g0,g1,gu,gt=[J(v,j)for v in cf]
        Vp=-g0/(24*(1-p));Vs=g1/(96*(1-sp))
        MR[0].append(J(n8,j));MR[1].append(-gu*D(u)**2/4-K*(u-1)*B(Vp,Vs,u))
        MR[2].append(gt-vt*B(Vp,Vs,t))
    U=[x[:3]+[-x[3]] for x in MR]
    pivs=[]
    for j in range(3):
        v=U[j][j];pivs.append(v)
        U[j]=[x/v for x in U[j]]
        for i in range(3):
            if i!=j:
                v=U[i][j]
                U[i]=[x-v*y for x,y in zip(U[i],U[j])]
    q3=[row[-1]for row in U]+[o]
    N5=mul(nod([z,o,ap]),q3)
    co=[J(mul([v/(p**j)for j,v in enumerate(A)],N5))for A in jq]
    DX=[X[0]*0,ev(q[1],t)+4*K*(t-1)/vt,ev(q[2],t)-(1-p*t)/vt]
    r0=[co[i]-DX[i]*co[0]/ev(q[0],t)for i in (1,2)]
    if not full:return r0
    return r0,dict(q3=q3,v_t=vt,eta=tt,piv=det,eqT=ev(d,t),hr=[vt*x-tt*y-r for x,y,r in zip(X,E,R)],
                   rv=[(co[i],DX[i]*co[0]/ev(q[0],t))for i in (1,2)],args=(p,u,t,r),co=co,Y=Y,dp=pivs)
