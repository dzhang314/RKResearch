"""Literal two-rough, two-truthful degree-eight old scalar gate."""
def add(p,q):
    p=list(p)+[0]*max(0,len(q)-len(p))
    q=list(q)+[0]*max(0,len(p)-len(q))
    return [a+b for a,b in zip(p,q,strict=True)]
def scale(p,s):return [a*s for a in p]
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def nodal(values):
    p=[1]
    for s in values:p=mul(p,[-s,1])
    return p
def val(p,t):
    r=0
    for v in reversed(p):r=r*t+v
    return r
def prim(p,one):
    return [0]+[u*one/(i+1)for i,u in enumerate(p)]
def I(p,t,one):
    return val(prim(p,one),t)
def det3(a):
    (x,y,z),(p,q,r),(u,v,w)=a
    return x*(q*w-r*v)-y*(p*w-r*u)+z*(p*v-q*u)
def solve(M,v):
    D=det3(M)
    return [det3([[v[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/D
            for k in range(3)],D
def jacobi(b,one):
    J4=[one/42,-one/3,4*one/3,-2*one,one]
    J5=[-one/132,5*one/33,-10*one/11,25*one/11,-5*one/2,one]
    return add(J5,scale(J4,b))
def eq(t,one,extra=False):
    h,e,c,beta,z,w=t
    Q=jacobi(beta,one)
    G=nodal([0,h,e])
    W=mul(G,[-z,one])
    A=[[I([0]*(i+j)+G,z,one)for j in range(5)]for i in range(2)]
    A+=[[I([0]*j+W,w,one)for j in range(5)]]
    l,piv=solve([row[:3]for row in A],[-row[4]-c*row[3]for row in A])
    LL=l+[c,one]
    K5=[0]+LL
    def card(s,others):
        p=mul(K5,nodal(others));den=val(p,s)
        return [v/den for v in p],den
    E,de=card(e,[h,z,w]); Z,dz=card(z,[h,e,w]); V,dw=card(w,[h,e,z])
    def moment(P,j):
        return I([0]*j+mul([one,-one],P),one,one)
    F=[]
    for i in range(3):
        p=prim([0]*i+K5,one)
        F.append(add(add(p,scale(Z,-val(p,z))),scale(V,-val(p,w))))
    S=[ [moment(p,j)for j in range(3)]for p in F]
    Y=[moment(E,j)for j in range(3)]
    D=[S[1][j]-h*S[0][j] for j in range(3)]
    a=D[1]/D[0]
    yy=Y[1]-a*Y[0]
    eta=(S[0][1]-a*S[0][0])/yy
    v=[S[2][j]-h*h*eta*Y[j] for j in range(3)]
    m=(one+a)/2
    U=v[1]-a*v[0]
    R=[
        D[2]-a*a*D[0],
        S[0][2]-eta*Y[2]-a*a*(S[0][0]-eta*Y[0]),
        v[2]-(a+m)*v[1]+a*m*v[0],
        U*val(Q,a)-(one-a)**2*beta*(z-a)*(w-a)/(6*582120),
        val(Q,z),val(Q,w)
    ]
    if extra:
        return R,dict(a=a,b=(one+2*a)/3,e=e,z=z,w=w,h=h,LL=LL,K=K5,
                      hightap=eta/val(K5,h),card_e=E,card_z=Z,card_w=V,
                      eta=eta,Y=Y,F=F,safe=[[S[i][j]-h**i*eta*Y[j]for j in range(3)]for i in range(2)],
                      m2=v,amp=U,Q=Q,guards=[piv,de,dz,dw,D[0],yy,eta,U,beta,val(Q,a),val(K5,h)])
    return R
