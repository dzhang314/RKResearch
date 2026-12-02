"""Finite rational circuit for the moving signed cofactor and actual eighth."""
from circuit import low,jac,polyTs,extend,dets,fit,hull,pp,pai,pm,psub,pd,pe,dot,rsump,row

def jp(p):return [p[0]*0]+[x/(j+1)for j,x in enumerate(p)]

def fixed_solve(cols,rhs):
    # Use a fixed diagonal pivot order. The replay guards each division
    # uniformly over the contraction box, not merely at the center.
    n=len(rhs)
    a=[[c[j]for c in cols]+[rhs[j]]for j in range(n)]
    pivots=[]
    for i in range(n):
        p=a[i][i]
        pivots.append(p)
        a[i]=[x/p for x in a[i]]
        for j in range(n):
            if j==i:continue
            p=a[j][i]
            a[j]=[x-p*y for x,y in zip(a[j],a[i])]
    return [a[j][-1]for j in range(n)],pivots

def model(a,b0,h,b,t6,t7,v,x8,full=False):
    z=a*0;o=z+1
    r,u=o*2/3,o*3/4
    es,lowY,lowG,L0,ps,H,S,p5=low(r,u,v,a,b0)
    fs,G,m,F,al,be,pj=jac(lowY,lowG,h,b)
    T=polyTs(G,ps)
    f6,Y,A,T,p6,*_=extend(lowY,L0,T,G,[H,S],t6)
    # The true third output is determined on five paid proper rows.
    Q=fit([dot(row0,[pe(G,x)*x*x for x in Y[:i+1]])/pe(G,y)
           for i,(row0,y) in enumerate(zip(A,Y))if i],Y[1:])
    _,qr,ea,C,F6=dets(Y,T,G,[H,S,Q])
    r0,r1,r2=[r for _,r in qr]
    q0,q1,q2=[q for q,_ in qr]
    a5=r0[5];rho=r1[5]/a5
    ee,rem=pd(psub(ea[1],pm(ea[0],rho)),F6)
    e7=pe(ee,t7)
    P5=fit([(dot(q,[x**5 for x in Y[:i+1]])-Y[i]**6/6)/pe(G,Y[i])
             for i,q in enumerate(A)if i],Y[1:])
    L5=hull(Y[1:])
    at=pe(ea[0],t7)
    psig=t7*at+pe(G,t7)*P5[4]*a5*pe(L5,t7)
    sig=-at/psig
    la=[o,sig]
    P5bar=psub(pp(la,P5),pm(L5,sig*P5[4]))[:5]
    Qbar=psub(pp(la,Q),pm(L5,sig*Q[4]))[:5]
    TB=[pp(la,Tj)for Tj in T[:5]]+[pai([z]*6+pm(la,o/6),pp(G,P5bar))]
    VB=[pp(la,H),pp(la,S),Qbar]
    Cbar=lambda p:rsump([pm(Tj,c)for Tj,c in zip(TB,p)])
    AB=[psub(pp(G,Vj),Cbar(rj))for Vj,rj in zip(VB,(r0,r1,r2))]
    Y7=[*Y,t7];F7=hull(Y7)
    a0,rA=pd(AB[0],F7)
    ae,rE=pd(psub(AB[1],pm(AB[0],rho)),F7)
    # Polynomial (not divided by y-t7) mixing pivot.
    eq=psub(q1,pm(q0,rho))
    y=x8/h
    et,qt=pe(eq,t7),pe(q0,t7)
    mq=eq[1]+eq[2]*(y+t7)
    p8=q0[1]*et-qt*mq
    D=(et*pe(a0,y)-qt*pe(ae,y))/p8
    ell=(pe(ae,y)-D*mq)/et
    gate=(pe(ae,y)+pe(la,y)*pe(eq,y))*D-pe(la,y)*(y-t7)*pe(ae,y)
    # Actual reflected scalar hull using two already paid physical clocks.
    W=[sum(F[k]*o/((k+1-j)*(k+2-j))for k in range(j+1,8))for j in range(7)]
    H4=hull([h*x for x in Y[1:5]])
    WM=pp(W,H4)
    cols=[pd([z]*j+WM,m)[1]for j in range(6)]
    E,piv=fixed_solve(cols,[o,sig/h,z,z,z,z])
    x6,x7=h*t6,h*t7
    aa,bb=pe(E,x6)/pe(m,x6),pe(E,x7)/pe(m,x7)
    slope=(bb-aa)/(x7-x6)
    inter=[aa-slope*x6,slope]
    Theta=-o/slope
    L=pm(psub(E,pp(inter,m)),Theta)
    ret=[es[0],L0[4][4],*fs,*f6,e7,pe(L,x8),gate]
    assert len(ret)==8
    if full:
        return ret,locals()
    return ret
