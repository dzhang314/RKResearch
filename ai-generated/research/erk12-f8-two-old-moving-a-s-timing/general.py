"""Genuine moving a,s family: true cubic frames, original r/highest, and first-unshared gate."""
from math import prod
from lift3 import ar,sum_poly

def struct(p,s,u,Q):
    mul,lin,nod,ev,ip,J,dv=ar(Q)
    o,z=Q(1),Q(0)
    tau=o/p
    K=[z,z,-s/2,(1+s)/3,-o/4]
    D=lambda v:v*(v-1)
    dp=(o/6+(1-s)*D(s)/(s*s))/8
    ds=(s*s/2-s**3/3)/8
    lv0=(1-p)*ev(K,o)/dp
    lv1=(1-p*s)*ev(K,s)/ds
    L=lambda y:lv0*(y-s)/(1-s)+lv1*(y-1)/(s-1)
    du=(1-p*u)*ev(K,u)/L(u)
    frames=[dp,ds,du]
    Y=[o,s,u]
    C=[nod(y for j,y in enumerate(Y)if i!=j)for i in range(3)]
    vv=[(1-p*y)/d for y,d in zip(Y,frames)]
    Z=nod([z,*Y])
    HC=[-4*y for y in K]
    HD=mul([z,o],sum_poly([[(d/(y*ev(c,y)))*v for v in c]for y,d,c in zip(Y,frames,C)],lin))
    q=[Z,HC,HD]
    jp=list(map(ip,q))
    vqp=[[v*ev(f,y)for v,y in zip(vv,Y)]for f in jp]
    S=[sum_poly([[g*v/ev(c,y)for v in c]for g,y,c in zip(V,Y,C)],lin)for V in vqp]
    norm0=prod(tau-y for y in Y)
    E=[sum(g/((tau-y)*ev(c,y))for g,y,c in zip(V,Y,C))+f[3]*L(tau)/norm0 for V,f in zip(vqp,q)]
    cross=[lin([x*v for v in f],[y*v for v in g],-o)for x,f,y,g in [(E[2],S[1],E[1],S[2]),(E[0],S[2],E[2],S[0]),(E[1],S[0],E[0],S[1])]]
    d=sum_poly([mul(a,b)for a,b in zip(jp,cross)],lin)
    for k in [z,z,*Y]:d=dv(d,k)
    return dict(quadratic=d,E=E,S=S,q=q,jq=jp,frames=frames,K=K,L=L,base=Y)

def mesh(p,a,s,u,t,r,Q,pivot=(1,2),full=False):
    mul,lin,nod,ev,ip,J,dv=ar(Q)
    o,z=Q(1),Q(0)
    sp=p*s;up=p*u;tp=p*t;ap=p*a
    d=struct(p,s,u,Q); E=d["E"];q=d["q"];jq=d["jq"]; L=d["L"]
    dp,ds,_=d["frames"]
    i,j=pivot
    X=[ev(f,t)for f in jq];R=[ev(f,t)for f in d["S"]]
    det=E[j]*X[i]-E[i]*X[j]
    vt=(E[j]*R[i]-E[i]*R[j])/det
    eta=(X[j]*R[i]-X[i]*R[j])/det
    Y=[p,sp,up,tp,r,ap,z,o]
    n8=nod(Y)
    cf=[nod(v for j,v in enumerate(Y)if i!=j)for i in range(4)]
    MR=[[],[],[]]
    def B(p,s0,x):return p*(x-s)/(1-s)+s0*(x-1)/(s-1)
    for j in range(4):
        g0,g1,gu,gt=[J(v,j)for v in cf]
        Vp=g0*dp/(1-p);Vs=g1*ds/(1-sp)
        MR[0].append(J(n8,j));MR[1].append(gu*ev(d["K"],u)-L(u)*B(Vp,Vs,u))
        MR[2].append(gt-vt*B(Vp,Vs,t))
    U=[x[:3]+[-x[3]]for x in MR];pivs=[]
    for j in range(3):
        v=U[j][j];pivs.append(v)
        U[j]=[x/v for x in U[j]]
        for i in range(3):
            if i!=j:
                v=U[i][j]
                U[i]=[x-v*y for x,y in zip(U[i],U[j])]
    q3=[row[-1]for row in U]+[o]
    N5=mul(nod([z,o,ap]),q3)
    co=[J(mul([v/p**j for j,v in enumerate(b)],N5))for b in jq]
    DX=[z,ev(q[1],t)+4*L(t)/vt,ev(q[2],t)-(1-p*t)/vt]
    prev=[(co[i],DX[i]*co[0]/ev(q[0],t))for i in (1,2)]
    gates=[q-r for q,r in prev]
    out=[ev(d['quadratic'],t),*gates]
    if not full:return out
    return out,dict(q3=q3,v_t=vt,eta=eta,piv=det,hr=[vt*x-eta*y-r for x,y,r in zip(X,E,R)],
                    rterms=prev,co=co,Y=Y,dp=pivs,d=d)

def final_test(p,a,s,u,t,r,rt,Q,tr=(5,6,8),interleaved=False):
    mul,pi,nd,ev,ip,J,_=ar(Q)
    o,z=Q(1),Q(0)
    F,d=mesh(p,a,s,u,t,r,Q,full=True)
    c=[*d['Y'][:6],*rt]
    N=[*c,z,o]
    g=[J(nd(y for k,y in enumerate(N)if k!=i))for i in range(9)]
    Dp,Ds,_=d["d"]["frames"]
    vp,vs=g[0]*Dp/(1-p),g[1]*Ds/(1-p*s)
    tau=o/p;zr=(vp*s-vs)/(vp-vs);xi=p*zr
    E3=lambda q:prod(q-v for v in (o,s,u))
    beta=d['eta']/E3(t)
    geom=E3(zr)*(zr-t)*beta / (E3(tau)*((zr-t)*beta-(tau-zr)))
    Qd=[prod(y-w for j,w in enumerate(c)if i!=j)for i,y in enumerate(c)]
    mat=[[sum(y**(i+j)/(y*qd*co)for y,qd,co in zip(c,Qd,g))for j in range(4)]+[geom-xi**i]for i in range(4)]
    for j in range(4):
        div=mat[j][j]
        mat[j]=[v/div for v in mat[j]]
        for i in range(4):
            if i!=j:
                v=mat[i][j]
                mat[i]=[a-v*b for a,b in zip(mat[i],mat[j])]
    W3=[row[-1]for row in mat]
    ss=[ev(W3,y)*(y-1)/co for y,co in zip(c,g)]
    X=[1-y for y in c]
    G=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    QH=lambda x:[x**(k+3)/(k+3)-x**(k+2)/(k+2)+x*G(x)/((k+2)*(k+3))for k in range(4)]
    allH=[QH(x)for x in X]
    k,j,l=tr
    aj,al=X[j],X[l]
    cv=lambda i:[allH[i][k+2]-(aj+al)*allH[i][k+1]+aj*al*allH[i][k]for k in range(2)]
    v,w,f=cv(j),cv(k),cv(l)
    det=lambda u,v:u[0]*v[1]-u[1]*v[0]
    cc=[ss[l]*det(v,w),-ss[k]*det(v,f),-ss[j]*det(f,w)]
    rr=[r0 for r0 in range(5,9)if r0 not in tr][0]
    dy=[o,s,u,t,r/p]
    Bl=lambda y:vp*(y-s)/(1-s)+vs*(y-1)/(s-1)
    dd=[(1-p*y)*Bl(y)/c for y,c in zip(dy,g)]
    P=[d['d']['L'](y)*Bl(y)/c for y,c in zip(dy,g)]
    pure=[[z,dd[0],dd[3],dd[4]],[z,P[0],P[3],P[4]]]
    yy=[z,o,t,r/p]
    Qz=nd(yy)
    frame=[Qz]
    for line in pure:
        ps=[[(v/ev(Pn,y))*x for x in Pn] for y,v,Pn in
            [(y,v,nd(x for j,x in enumerate(yy)if j!=i))for i,(y,v) in enumerate(zip(yy,line))]]
        frame.append(sum_poly(ps,pi)+[z])
    D0=[ev(Qz,s),ev(frame[1],s)-dd[1],ev(frame[2],s)-P[1]]
    D1=[ev(Qz,u),ev(frame[1],u)-dd[2],ev(frame[2],u)-P[2]]
    cross=[D0[1]*D1[2]-D0[2]*D1[1],D0[2]*D1[0]-D0[0]*D1[2],D0[0]*D1[1]-D0[1]*D1[0]]
    f=[sum(x*y for x,y in zip(cross,W))for W in zip(*frame)]
    if interleaved:
        # The fifth actual row r here is now named w; future shared r is the omitted label rr.
        # These are the two genuine earlier t,w actuations after compensating s,u.
        qq=d["d"]["q"]
        Mit=[ev(qq[0],t),ev(qq[1],t)+4*P[3],ev(qq[2],t)-dd[3]]
        Miw=[ev(qq[0],r/p),ev(qq[1],r/p)+4*P[4],ev(qq[2],r/p)-dd[4]]
        cross=[Mit[1]*Miw[2]-Mit[2]*Miw[1],Mit[2]*Miw[0]-Mit[0]*Miw[2],Mit[0]*Miw[1]-Mit[1]*Miw[0]]
        f=[sum(x*y for x,y in zip(cross,W))for W in zip(qq[0],qq[1],qq[2]+[z])]
    tails=nd([z,o]+[x for i,x in enumerate(c)if i>=5 and i!=rr])
    base=mul([v/p**j for j,v in enumerate(ip(f))],tails)
    jr=J(base)
    return [*F,*(ev(d["q3"],a)for a in rt),sum(cc),jr],dict(Y=N,mix=ss,xi=xi,cc=cc,jr=jr,
                                                            front=allH,qr=base,cross=cross,rat=geom)
