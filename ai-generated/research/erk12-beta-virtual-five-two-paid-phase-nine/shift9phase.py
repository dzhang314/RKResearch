"""Exact nine-shift and ordinary-ten continuation with five true receivers."""
from base9 import *
from gate import polyfit

def carrier(B,m=2):
    A,p,b,c,AZ,pz,bz,X,EA,EAz=B
    raw=[F(0),F(E)]+c[9:]
    N0=nod(raw);DN0=derivative(N0)
    quot=lambda q:pol(DN0,q)*pol(W.V,q)/(q-POLE)
    a,b,t=c[-3:];rt=-T(0,t);rb=m*rt
    L=interp(t,b,-T(1,t)/rt,(t*(T(0,b)+rb)-T(1,b))/rb)
    P=interp(t,b,F(0),rt*(T(0,b)+rb)/rb)
    n=rt*T(0,a)+(rb-rt)*(t*T(0,a)-T(1,a))/(t-b)
    d=rt+(rb-rt)*(t-pol(L,a))/(t-b)-pol(P,a)
    ra=-n/d
    Qs=polyfit([a,b,t],[w*r*quot(q)for w,r,q in zip(p[-3:],(ra,rb,rt),(a,b,t),strict=True)])
    f=[pol(Qs,z)/quot(z)for z in raw]
    z=(X-POLE)*pol(Qs,X)/(pol(N0,X)*pol(derivative(W.V),X))
    def lc(i):return prod((D0-UF[j])/(UF[i]-UF[j])for j in range(3)if i!=j)
    S=[f[0]]+[F(0)]*5+[f[1]*lc(i)for i in range(3)]+f[2:]
    assert S[-3:]==[w*r for w,r in zip(p[-3:],(ra,rb,rt),strict=True)]
    assert all(S[i]for i in (0,6,7,8,9,10,11,12,13,14,15))
    assert z/z==1
    return S,z,L,P,Qs

def cont(rs=U0,m=2):
    raw=baseline(rs)
    A,p,b,c,AZ,pz,bz,X,EA,EAz=raw
    assert not any(u for a in A[11:]for u in a[11:])
    Ts=catalog(6);lo=[t for t in Ts if deg(t)<=5]
    D,Qs=profiles(raw,[W(0)]*5,Ts)
    S,Sz,L,P,Poly=carrier(raw,m)
    C=[p,[u*x for u,x in zip(p,c,strict=True)],S,
          [u*x*x for u,x in zip(p,c,strict=True)],[u*x for u,x in zip(S,c,strict=True)]]
    Cz=[pz,pz*X,Sz,pz*X**2,Sz*X]
    Out=[[u*T(0,x)+v for u,x,v in zip(p,c,S,strict=True)],
         [u*T(1,x)+v*pol(L,x)for u,x,v in zip(p,c,S,strict=True)],
         [v*pol(P,x)for v,x in zip(S,c,strict=True)],
         [u*T(2,x)for u,x in zip(p,c,strict=True)],[F(0)]*16]
    Oz=[pz*T(0,X)+Sz,pz*T(1,X)+Sz*pol(L,X),Sz*pol(P,X),pz*T(2,X),W(0)]
    A=[list(a)for a in A]
    extra=[W(0)]*5
    for j in range(16):
        pos=list(range(max(j+1,13),16))
        rhs=[out[j]-sum(w[i]*A[i][j]for i in range(j+1,16))-(tc(wz*AZ[j])if j<11 else 0)
             for out,w,wz in zip(Out[:3],C[:3],Cz[:3],strict=True)]
        if pos:
            v=sol([[w[i]for i in pos]for w in C[:len(pos)]],rhs[:len(pos)])
            assert all(dot([w[i]for i in pos],v)==r for w,r in zip(C[:3],rhs,strict=True))
            for i,a in zip(pos,v,strict=True):A[i][j]+=a
        else:assert not any(rhs)
    inv=[[v for v in sol([w[-3:]for w in C[:3]],[F(j==k)for j in range(3)])]for k in range(3)]
    extra[-3:]=[sum((u*v for u,v in zip(Oz[:3],d,strict=True)),W(0))for d in zip(*inv,strict=True)]
    def adj(w,wz):
        return ([sum(w[i]*A[i][j]for i in range(j+1,16))+(tc(wz*AZ[j])if j<11 else 0)
                 for j in range(16)],sum((v*u for v,u in zip(extra,w[11:],strict=True)),W(0)))
    for w,wz,o,oz in zip(C[:3],Cz[:3],Out[:3],Oz[:3],strict=True):assert adj(w,wz)==(o,oz)
    M=[f[:11]+[tc(z*X**k)for k in range(3)]for f,z,_ in D.values()]
    def r(k):
        f0,z0=adj(C[k],Cz[k])
        d=[a-b for a,b in zip(Out[k],f0,strict=True)];dz=Oz[k]-z0
        return [dot(d,f)+tc(dz*z)for f,z,_ in D.values()]
    x,y=[rect(M,r(k),13,F,True)for k in (3,4)]
    B=[w[11:]for w in C]
    xx=sol(B,[F(0)]*3+[F(1),F(0)])
    yy=sol(B,[F(0)]*3+[F(0),F(1)])
    for i in range(5):
        for j in range(11):A[i+11][j]+=xx[i]*x[j]+yy[i]*y[j]
        extra[i]+=W(x[11:])*xx[i]+W(y[11:])*yy[i]
    for w,wz,o,oz in zip(C[:3],Cz[:3],Out[:3],Oz[:3],strict=True):assert adj(w,wz)==(o,oz)
    assert all(not any(r(k))for k in (3,4))
    dif=[[a-b for a,b in zip(x,y,strict=True)]for x,y in zip(A,raw.A,strict=True)]
    assert all(not (dot(dif[i],f[:i])+tc(extra[i-11]*z))for i in range(11,16)for f,z,_ in [D[t]for t in lo])
    g,gz=adj(b,bz)
    EA=[(u-v)/B20 for u,v in zip(p,g,strict=True)]
    EAz=(pz-gz)/B20
    msg('three full, two actual graded adjoints and exact chronological low reads')
    return Control(Base(A,p,b,c,AZ,pz,bz,X,EA,EAz),extra,S,Sz,L,P,Poly)

def check(v):
    B,extra,S,Sz,L,P,Poly=v
    A,p,b,c,AZ,pz,bz,X,EA,EAz=B
    D,PA=profiles(B,extra,catalog(11))
    counts=[0]*4
    for t,(f,z,e) in D.items():
        n=deg(t)
        if n<=8:assert not (dot(S,f)+tc(Sz*z));counts[2]+=1
        if n<=7:assert not (dot(S,[u*x for u,x in zip(f,c,strict=True)])+tc(Sz*X*z));counts[3]+=1
        if n<=9:assert dot(p,f)+tc(pz*z)==Q(1,n*(n+1));counts[0]+=1
        if n<=10:assert dot(b,f)+tc(bz*z)+B20*e==Q(1,n);counts[1]+=1
        if n<=5:assert PA[t][2]==1
    u=tuple(sorted(((((),)*5),(),(),())))
    f,z,e=D[u]
    delta=dot(p,f)+tc(pz*z)-Q(1,110)
    f,z,e=D[(u,)]
    assert delta and dot(b,f)+tc(bz*z)+B20*e-Q(1,11)==10*delta
    g=((((),)*8),)
    f,z,e=D[g]
    delta2=dot(p,f)+tc(pz*z)-Q(1,110)
    assert delta2==9*Poly[-1] and delta2
    assert counts==[486,1205,200,85]
    y=yr()
    def enclosure(d):
        v=pol([Q(str(a))for a in d.a.coeffs()],y)
        assert v.sign()
        return v.show()
    msg(*counts,'; explicit p10 failures (one high+three leaves and unary bush)',enclosure(delta),enclosure(delta2))
    return delta,delta2

if __name__=='__main__':
    audit_real()
    check(cont())
