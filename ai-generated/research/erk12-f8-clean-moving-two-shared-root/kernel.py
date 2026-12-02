"""Original independent clean first shared t arithmetic, generic over exact/outward scalars."""
from math import prod
from functools import reduce

def run4(X,Q,details=False):
    s,u,e,tp=X
    o,zero=Q(1),Q(0)
    P0=[o,s,u]
    D=lambda x:x*(x-1)
    I=lambda x:x**3/3-x*x/2
    P=lambda x:x*x/2-x**4/4
    G=lambda x:x**3-x
    C=[1/prod(x-y for j,y in enumerate(P0)if i!=j)for i,x in enumerate(P0)]
    ws=C[1]/I(s)
    def mom(z,w,r):
        M=lambda j:z+ws*s**j+w*u**j
        d=(M(3)/3-M(2)/2-r*D(u))/D(s)
        h=M(2)/2-d*s-r*u
        return M,d,h
    def row(z,w,r):
        M,d,h=mom(z,w,r)
        return d*(P(s)+(s+1)*I(s))+r*(P(u)+(s+1)*I(u))+h*(Q(1,4)-(s+1)/6), M(5)/5-d*s**4-r*u**4-h
    lr=row(zero,zero,e)
    M0=row(o,zero,e)
    M1=row(zero,o,e)
    a,b=M0[0]-lr[0],M1[0]-lr[0]
    c,d=M0[1]-lr[1],M1[1]-lr[1]
    pv=a*d-b*c
    w0=(b*lr[1]-d*lr[0])/pv
    w2=(c*lr[0]-a*lr[1])/pv
    _,dS,h=mom(w0,w2,e)
    dp,ds,du=C[0]/w0,I(s),C[2]/w2
    beta=(I(u)-du)/D(s)
    k=e/w0
    g=(I(o)-dp-k*D(u))/D(s)
    early=dS*ds+e*du-h/6
    wts=[w0,ws,w2]
    di=[dp,ds,du]
    Pi=[P(o)+g*G(s)+k*G(u),P(s),P(u)+beta*G(s)]
    pqr=sum(a*b for a,b in zip(wts,Pi))
    tau=sum(a*b*y for a,b,y in zip(wts,Pi,P0))/pqr
    n0=[x/tau for x in P0]
    tc=tp*tau
    F=[*n0,tp,zero,o]
    def mul(a,b):
        c=[zero]*(len(a)+len(b)-1)
        for j,l in enumerate(a):
            for k,r in enumerate(b):c[j+k]=c[j+k]+l*r
        return c
    def plus(a,b):
        return [(a[j] if j<len(a)else zero)+(b[j]if j<len(b)else zero)for j in range(max(len(a),len(b)))]
    def nod(xs):return reduce(mul,([-v,o]for v in xs),[o])
    def ev(A,x):
        v=zero
        for r in reversed(A):v=v*x+r
        return v
    def J(A,y=o):return y*ev([x/(j+1)for j,x in enumerate(A)],y)
    fix=nod(F)
    scf=[nod(x for j,x in enumerate(F)if j!=i)for i in range(4)]
    base=[[o],[-o,2*o],[o,-6*o,6*o],[-o,12*o,-30*o,20*o],[o,-20*o,90*o,-140*o,70*o]]
    mr=[[J(mul(b,f))for b in base]for f in scf]
    MM=[[J(mul(v,r))for v in base]for r in (fix,[zero]+fix)]
    for i in (1,2):
        MM.append([di[i]/(tau-P0[i])*mr[i][j]-di[0]/(tau-1)*mr[0][j]for j in range(5)])
    # These original rows fix four lower Legendre coefficients; their signs are irrelevant.
    U=[r[:4]+[-r[4]]for r in MM]
    for j in range(4):
        divisor=U[j][j]
        U[j]=[z/divisor for z in U[j]]
        for i in range(4):
            if i!=j:
                w=U[i][j]
                U[i]=[a-w*b for a,b in zip(U[i],U[j])]
    sol=[r[-1]for r in U]+[o]
    q4=[zero]
    for a,f in zip(sol,base):q4=plus(q4,[a*b for b in f])
    cf=[sum(a*b for a,b in zip(row,sol))for row in mr]
    dt=dp*cf[0]*(tau-tc)/(cf[3]*(tau-1))
    Pt=(Pi[0]*cf[0]*(s-tc)+Pi[1]*cf[1]*(tc-1))/(cf[3]*(s-1))
    piv=D(s)*G(u)-D(u)*G(s)
    qd,qm=I(tc)-dt,tc**4/4-tc*tc/2+Pt
    Ts=(qd*G(u)-qm*D(u))/piv
    Tu=(D(s)*qm-G(s)*qd)/piv
    A,Bc=dp+Q(1,6),-(Pi[0]-Q(1,4))
    phi=[A*x+Bc*y for x,y in zip(Pi,di)]+[A*Pt+Bc*dt]
    ll=[prod((tc-x)/(y-x)for j,x in enumerate(P0)if i!=j)for i,y in enumerate(P0)]
    def test(A,sr,ur):
        T0=-J(A)+g*sr+k*ur
        T1=-J(A,s)
        T2=-J(A,u)+beta*sr
        T3=-J(A,tc)+Ts*sr+Tu*ur
        return cf[3]*T3-sum(v*q*l for v,q,l in zip(cf[:3],[T0,T1,T2],ll))
    F0=[zero,tc,-(1+tc),o]
    M0=[zero]+F0
    Fv=[zero,phi[0]*tc/(tc-1)-phi[3]/(tc*(tc-1)),(phi[3]/tc-phi[0])/(tc-1)]
    out=[early,test(M0,ev(M0,s),ev(M0,u)),test(Fv,ev(Fv,s)-phi[1],ev(Fv,u)-phi[2])]
    if details:return out,q4,F,di,Pi,(tau,tc,g,k,beta,Ts,Tu),cf,pqr,phi,test(F0,ev(F0,s),ev(F0,u))
    return out

def use4(X,Q,detail=False):
    s,u,e,tp,vp=X
    out,q4,F,di,Pi,shape,cf,pqr,phi,_=run4([s,u,e,tp],Q,True)
    o,zero=Q(1),Q(0)
    def mul(a,b):
        c=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]=c[i+j]+x*y
        return c
    def nod(xs):return reduce(mul,([-r,o]for r in xs),[o])
    def ev(A,x):
        z=zero
        for c in reversed(A):z=z*x+c
        return z
    def J(A,y=o):return y*ev([x/(j+1)for j,x in enumerate(A)],y)
    def deflate(A,x):
        B=list(A[1:])
        for j in range(len(B)-2,-1,-1):B[j]=B[j]+x*B[j+1]
        return B,A[0]+x*B[0]
    tau,t,g,k,beta,Ts,Tu=shape
    Y=[o,s,u]
    D=lambda x:x*(x-1)
    G=lambda x:x**3-x
    I=lambda x:x**3/3-x*x/2
    w=vp*tau
    cd,rem=deflate(q4,vp)
    co=J(mul(nod(F),cd))
    dproj=di[0]*cf[0]*(tau-w)/(tau-1)
    pproj=(Pi[0]*cf[0]*(s-w)+Pi[1]*cf[1]*(w-1))/(s-1)
    pvt=D(s)*G(u)-D(u)*G(s)
    def gs(a,b):return (a*G(u)-b*D(u))/pvt,(D(s)*b-G(s)*a)/pvt
    T0=gs(co*I(w)-dproj,co*(w**4/4-w*w/2)+pproj)
    T1=gs(-D(t),-G(t))
    A1=[zero,zero,t,-(1+t),o]
    B=[zero,(phi[0]*t-phi[3]/t)/(t-1),(phi[3]/t-phi[0])/(t-1)]
    ll=[prod((w-x)/(y-x)for j,x in enumerate(Y)if i!=j)for i,y in enumerate(Y)]
    G0=[];G1=[]
    for A,a,b in [(A1,ev(A1,s),ev(A1,u)),(B,ev(B,s)-phi[1],ev(B,u)-phi[2])]:
        Ti=[-J(A,1)+g*a+k*b,-J(A,s),-J(A,u)+beta*a]
        G0.append(-co*J(A,w)+T0[0]*a+T0[1]*b-sum(x*y*z for x,y,z in zip(cf,ll,Ti)))
        G1.append(T1[0]*a+T1[1]*b)
    det=G0[0]*G1[1]-G0[1]*G1[0]
    h= (G1[1]*ev(A1,s)-G1[0]*(ev(B,s)-phi[1])) / (s*(s-1)*(s-t))
    H3=[zero,t,-(1+t),o,zero]
    q=[G1[1]*a-G1[0]*b-h*c for a,b,c in zip(A1,B+[zero]*2,H3)]
    P=[zero]+[-a*tau**(j+1)/(j+1)for j,a in enumerate(q)]
    L=mul([zero,-o,o],q4)
    O,Rem=deflate(L,vp)
    mesh_gate=J(mul(O,P))
    out=out+[rem,mesh_gate]
    if detail==2:return out,det,mesh_gate,h,q,P
    if detail: return out,q4,F,di,Pi,shape,cf,pqr,phi,co,(dproj,pproj),T0,T1,G0,G1
    return out
