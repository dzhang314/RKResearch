"""Original independent clean first shared t arithmetic, generic over exact/outward scalars."""
from math import prod
from functools import reduce

def run3(X,Q,details=False):
    u,e,tp=X
    o,zero=Q(1),Q(0)
    s=Q(1,2)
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
