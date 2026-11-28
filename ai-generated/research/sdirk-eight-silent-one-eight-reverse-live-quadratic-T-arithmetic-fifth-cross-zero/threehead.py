"""Literal nonzero fourth gives an actual shape pencil linear in terminal ratio."""
from base_model import *
from itertools import combinations

# r = terminal ratio F(x)/S(x); s = actual normalized fourth.
@lru_cache(None)
def pencil(front):
    A,B,m=map(red,(2+2*t,2-2*t,zero) if front=='star' else (2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((A-1)/2,(B-1-m)/2))
    a,b,q=g*A,g*B,g*s
    x=1-g;c=red(x-g*u);k=red(1+2*u-u*u)
    H=ev([red(v*inv_constant(red(-Q(4,3)+2*(A+B)-2*A*B))) for v in
          (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    C0=red(g*g*(B-A)*(s-A)*(s-B));Delta=red(C0*H)
    E=(a,b,q,c,x)
    cb=lambda e:ev(L4,e)
    rows=[[],[],[]]
    T=[]
    for i,e in enumerate(E):
        oth=[w for j,w in enumerate(E) if i!=j]
        P=one
        for j,n in combinations(range(4),2):P=red(P*(oth[n]-oth[j]))
        T.append(red((-1)**(4-i)*P*cb(e)))
    for col in (0,1,2):
        S=[red(e*cb(e) if col==0 else (-cb(e) if col==1 else ev(L3,e))) for e in E]
        Sa,Sb,Sq,Sc,Sx=S
        def F(e):
            return red((s-B)*H*inv_constant(ha)*Sa*(e-b)*(e-q)
                      -(s-A)*H*inv_constant(hb)*Sb*(e-a)*(e-q)
                      +(B-A)*Sq*(e-a)*(e-b))
        Fa,Fb,Fq,Fc,Fx=[F(e) for e in E]
        assert Fa==red(Delta*inv_constant(ha)*Sa) and Fb==red(Delta*inv_constant(hb)*Sb)
        assert Fq==red(C0*Sq)
        Q0=red(k*k*(T[0]*(Delta*inv_constant(ha))**2*Sa+
                     T[1]*(Delta*inv_constant(hb))**2*Sb+T[2]*C0*C0*Sq))
        Q1=red(k*k*T[4]*Fx+2*k*T[3]*Fc)
        rows[0].append(red(Fx-r*Sx))
        rows[1].append(red(k*Fc-2*r*Sc))
        rows[2].append(red(Q0+r*Q1))
    X,Y,Z=rows
    J0,J1,J2=[red(X[i]*Y[j]-X[j]*Y[i]) for i,j in ((1,2),(2,0),(0,1))]
    D=red(J0*Z[0]+J1*Z[1]+J2*Z[2])
    assert all(f.degrees()[3]<=1 for w in rows for f in w)
    assert D.degrees()[3]<=3
    print(front,'linearized shape-pencil entries gamma,z,s',
          [[f.degrees()[2:] for f in w] for w in rows],
          'cross-products',[f.degrees()[2:] for f in (J0,J1,J2)],
          'det',D.degrees()[2:],flush=True)
    return rows,D,(J0,J1,J2),(A,B,a,b,q,c,x,k,H,C0,Delta,T)

if __name__=='__main__':
    for f in ('star','arithmetic'):pencil(f)

def try_divisor(A,B,i):
    # Univariate division with leading coefficient constant in t,u or pure gamma times it.
    m=B.degrees()[i]
    a=coeff(B,i,m)
    j=0
    if i!=2 and a.degrees()[2]>0:
        j=a.degrees()[2]
        assert a==red(coeff(a,2,j)*g**j)
        a=coeff(a,2,j)
    iv=inv_constant(a)
    out=zero
    while A and A.degrees()[i]>=m:
        n=A.degrees()[i]-m
        e=coeff(A,i,m+n)
        if j:
            if any(k[2]<j for k in e.to_dict()):return None
            e=C.from_dict({k[:2]+(k[2]-j,)+k[3:]:c for k,c in e.to_dict().items()})
        w=red(e*iv)*C.gens()[i]**n
        out+=w;A=red(A-w*B)
    return out if not A else None

def units(front):
    rows,D,Js,geo=pencil(front)
    A,B,a,b,q,c,x,k,H,C0,Delta,_=geo
    gs=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),
        (x-q,4),(c-q,4),(H,4),(r,3))
    kept=[]
    for f in (D,*Js):
        cnt=[]
        for e,i in gs:
            j=0
            while (p:=try_divisor(f,e,i)) is not None:
                assert red(p*e)==f
                f=p;j+=1
            cnt.append(j)
        kept.append((tuple(cnt),f.degrees()[2:],f))
    print(front,'det + cross-product exact guard exponents, deflated degrees',
          [(a,b) for a,b,c in kept],flush=True)
    return kept

if __name__=='__main__':
    for f in ('star','arithmetic'):units(f)
