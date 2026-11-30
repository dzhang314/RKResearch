"""Literal early copy, causal eighth, and two degree-seven restoration inputs."""
from fractions import Fraction
from poly import ev, cf, add, sub, sc, mul, J, hull, card, inter, act, quot, read

C0=("0","1/4","1/2","3/4","1","1")
A0=(("0",),("1/8","1/8"),("-1/12","2/3","-1/12"),
    ("1/8","1/4","1/4","1/8"),("0","4/7","-1/7","4/7","0"),
    ("7/90","16/45","2/15","16/45","7/90","0"))
H0=("0","1/384","-1/48","1/128","-1/84","0")


def transpose(a):
    return list(map(list,zip(*a)))


def deriv(p):
    return [i*a for i,a in enumerate(p) if i]


def solved(A,b,nz,key):
    n=len(b)
    W=[r[:]+[z] for r,z in zip(A,b)]
    for i in range(n):
        piv=[j for j in range(i,n) if nz(W[j][i])]
        assert piv,("singular",i)
        j=max(piv,key=lambda j:key(W[j][i]))
        W[i],W[j]=W[j],W[i]
        for j in range(i+1,n):
            a=W[j][i]/W[i][i]
            for k in range(i+1,n+1):
                W[j][k]-=a*W[i][k]
    z=[0]*n
    for i in reversed(range(n)):
        z[i]=(W[i][n]-sum(W[i][j]*z[j] for j in range(i+1,n)))/W[i][i]
    return z


def feat(c,h,d,m):
    return [[x**i for i in range(d+1)]+[y*x**j for j in range(m+1)]
            for x,y in zip(c,h)]


def head(q):
    o,i=q(0),q(1)
    c,h=list(map(q,C0)),list(map(q,H0))
    A=[list(map(q,row)) for row in A0]
    T=[[o],[o],[i]]
    R=[]
    for k in range(3,6):
        T.append(inter(c[1:k],[(read(w,[x**k for x in c])-y**(k+1)/(k+1))/v
                       for w,y,v in zip(A[1:k],c[1:k],h[1:k])]))
    for k in range(3):
        R.append(inter(c[1:k+3],[read(w,[y*x**k for x,y in zip(c,h)])/v
                       for w,v in zip(A[1:k+3],h[1:k+3])]))
    return c,h,A,T,R


def check_head():
    c,h,A,T,R=head(Fraction)
    for w,t,g in zip(A,c,h):
        for j in range(6):
            assert read(w,[a**j for a in c])==t**(j+1)/(j+1)+g*ev(T[j],t)
        for j in range(3):
            assert read(w,[hh*a**j for hh,a in zip(h,c)])==g*ev(R[j],t)
    print("all 54 fixed physical Boole scalar/marked reads are exact over Q")


def model(v,t,r,q,nz,key):
    a,z,b=v
    o,i=q(0),q(1)
    c,h,A,TT,RR=head(q)
    H=inter(c[1:5],h[1:5])
    M=hull(c[:5])
    Qs=[[-i,i],[-i,o,i]]
    Ps=[inter(c[:5],[-g*ev(Q,x) for g,x in zip(h[:5],c[:5])]) for Q in Qs]
    P=Ps[0]
    # (c-1)h equals -P at every earlier physical coordinate.
    E=a*(t-1)+ev(P,t)
    assert nz(E) and nz(a) and nz(a-ev(H,t))
    d=(a*ev(add(sub(RR[1],RR[0]),act(TT,P)),t)+ev(J(P),t))/E
    A7=solved(transpose(feat(c,h,4,0)),
        [t**(k+1)/(k+1)+a*ev(TT[k],t)-d*t**k for k in range(5)]
        +[a*(ev(RR[0],t)-d)],nz,key)+[d]
    c7,h7=c+[t],h+[a]
    et=((read(A7,[y**5 for y in c7])-t**6/6)/a-ev(TT[5],t))/(a-ev(H,t))
    er=(read(A7,[w*y*y for y,w in zip(c7,h7)])/a-ev(RR[2],t))/(a-ev(H,t))
    T=TT[:5]+[sub(TT[5],sc(H,et))]
    R=RR[:2]+[sub(RR[2],sc(H,er))]
    Ps=[sub(P,sc(M,(ev(P,t)+a*ev(Q,t))/ev(M,t))) for P,Q in zip(Ps,Qs)]
    k=[ev(P,z)+b*ev(Q,z) for P,Q in zip(Ps,Qs)]
    val=[ev(J(P),z)+b*ev(add(act(T,P),act(R,Q)),z)
                   +b*b*(et*cf(P,5)+er*cf(Q,2)) for P,Q in zip(Ps,Qs)]
    F=[k[0]*val[1]-k[1]*val[0]]
    B=hull([o,i,r])
    sq=mul(B,B)
    restoration=[deriv(sq),deriv([o]+sq)]
    for Q in restoration:
        L=inter(c[1:5],[ev(Q,y)/v for y,v in zip(c[1:5],h[1:5])])
        e=(ev(Q,t)/a-ev(L,t))/(a-ev(H,t))
        F.append(ev(Q,z)-b*(ev(L,z)+e*(b-ev(H,z))))
    late=ev(Ps[0],r)*k[1]-ev(Ps[1],r)*k[0]
    return F, (A+[A7],c7,h7,T,R,et,er,k,late,restoration)


def rows(v,t,r,q,nz,key):
    a,z,b=v
    F,(A,c,h,T,R,et,er,k,late,restoration)=model(v,t,r,q,nz,key)
    assert nz(k[0]) and nz(late)
    c,h=c+[z],h+[b]
    row=solved(transpose(feat(c,h,5,1)),
        [z**(j+1)/(j+1)+b*ev(T[j],z)+(et*b*b if j==5 else 0) for j in range(6)]
        +[b*ev(P,z) for P in R[:2]], nz,key)
    A.append(row)
    c,h=c+[r],h+[q(0)]
    feature=feat(c,h,5,2)
    A.append(solved(transpose(feature),[r**(j+1)/(j+1) for j in range(6)]+[q(0)]*3,nz,key))
    D=transpose([solved(feature,[q(int(i==j)) for j in range(9)],nz,key)[:6] for i in range(9)])
    return A,c,h,D,T,R,et,er,restoration
