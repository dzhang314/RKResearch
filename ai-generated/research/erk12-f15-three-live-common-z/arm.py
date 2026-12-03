"""Three independently live first-adjoint raw entries with the actual low barycentric line."""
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

def jacs(one):
    J=[
        [one],
        [-one/2,one],
        [one/5,-one,one],
        [-one/14,9*one/14,-3*one/2,one],
        [one/42,-one/3,4*one/3,-2*one,one],
        [-one/132,5*one/33,-10*one/11,25*one/11,-5*one/2,one],
    ]
    J.append(add(mul([-one/2,one],J[5]),scale(J[4],-one*582120/9513504)))
    return J

def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def sol2(a,b,r):
    d=det2(a,b)
    return [(r[0]*b[1]-r[1]*b[0])/d,(a[0]*r[1]-a[1]*r[0])/d],d
def dot(v,w):
    return sum(a*b for a,b in zip(v,w,strict=True))

def divlin(p,r):
    q=[p[-1]]*(len(p)-1)
    for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+r*q[j+1]
    return q,p[0]+r*q[0]

def card(c,i):
    p=nodal(c[:i]+c[i+1:])
    return scale(p,1/val(p,c[i]))

def raw(t,o,branch=None,bval=None):
    rs,u,x,y,a,b,h,e,z,w,th=t
    zero=o*0
    old=[zero,rs,u,x,y,h,e,z,w]
    rr=[a,b,w,o]
    K=nodal(old);K5=nodal(old[:5])
    A=o-a;B=o-b;S=o-w
    ka,kb=val(K,a),val(K,b)
    LA=I(mul(K,nodal([b,o])),o,o)/(ka*(a-b)*(a-o))
    LB=I(mul(K,nodal([a,o])),o,o)/(kb*(b-a)*(b-o))
    LW=o/7
    L1=I(mul(K,nodal([a,b])),o,o)/(val(K,o)*(o-a)*(o-b))
    chi=-LB*kb/(LA*ka)
    V0=4*A*B-2*A*S-6*B*S;V1=6*A*S-9*B*S
    P0=6*A*S*S-4*B*B*S+2*B*S*S
    P1=-12*A*B*B+42*A*B*S-18*A*S*S-6*B*B*S-3*B*S*S
    P2=9*A*B*S-9*B*S*S
    aa=A*A*V1*3*(B-S)+chi*B*B*P2
    bb=A*A*(V0*3*(B-S)+V1*S)+chi*B*B*P1
    cc=A*A*V0*S+chi*B*B*P0
    if branch is None and bval is None:return aa,bb,cc
    disc=bb*bb-4*aa*cc
    beta=(-bb+branch*(disc.sqrt() if hasattr(disc,"sqrt") else disc**(o/2)))/(2*aa)if bval is None else bval
    Ra=2*S/3+beta*(S-A);Rb=2*S/3+beta*(S-B)
    wb=B*B*(B/3-Rb/2)/(S*(S-Rb))
    d1b=S*wb-B*B/2
    d1a=chi*d1b
    P=A*A/2+d1a;R=A**3/3+Ra*d1a
    ba=(S*P-R)/(B*(S-B));wa=(R-B*P)/(S*(S-B))
    ds=[d1a*LA,d1b*LB,-LW*S*S/2]
    rd=[Ra*ds[0],Rb*ds[1],(2*S/3)*ds[2]]
    v0=ka/(a-w);v1=kb/(b-w);vw=-(ds[0]*v0+ds[1]*v1)/ds[2]
    v=[v0,v1,vw]
    return dict(old=old,raw=rr,K9=K,K5=K5,lam=[LA,LB,LW,L1],
                M=[ba,wa,wb],eta=ds,rho=rd,v=v,beta=beta,chi=chi,
                etaNv=ds[1]*LA/LB*ba*v0+ds[2]*(LA/LW*wa*v0+LB/LW*wb*v1),
                disc=disc,coeff=[aa,bb,cc],t=t,
                guards=[aa,disc,beta,LA,LB,LW,L1,S-Rb,ds[0],ds[1],ds[2],rd[0],rd[1],rd[2],
                        ka,kb,vw,wa,wb,ba,(S-B),S,B,A])

def ingress(t,o,branch,extra=False):
    G=raw(t,o,branch)
    old=G["old"];rc=G["raw"];lam=G["lam"];v=G["v"];K9=G["K9"];K5=G["K5"]
    rho,u,x0,y0,a,b,h,e,z,w,th=t
    s,x,y=u/rho,x0/rho,y0/rho
    zero=o*0
    N=mul(K9,nodal([a,b,o]))
    e12=-I(N,o,o);e13=(sum(old)+a+b+o)*e12-I([zero]+N,o,o)
    J=jacs(o)
    J.append(add(mul([-o/2,o],J[6]),scale(J[5],-o*9513504/154594440)))
    L7=K9[8]+w
    tar=lambda p:sum(ll*(o-c)*val(p,c)*v0 for ll,c,v0 in zip(lam[:3],rc[:3],v,strict=True))
    c3=35280*(tar(J[3])+e12)
    c4=582120*(tar(J[4])-(3-L7)*e12+e13)
    vis=add(add(add(J[7],scale(J[6],L7+7*o/2)),scale(J[4],c4)),scale(J[3],c3))
    for i,j in enumerate((6,120,2100)):
        vis=add(vis,scale(J[i],tar(J[i])*j))
    K3=nodal([zero,o,s])
    B=[[I([zero]*j+K3,vv,o)for j in range(3)]for vv in (o,s,x)]
    def pb(f):
        return mul(K3,solve(B,[c*val(f,c)/rho for c in old[1:4]])[0])
    pi,pv=pb(J[5]),pb(vis)
    f=(12*th*th-45*th+40)/(15*(th-2)**2);g=2/th
    z0=th*f
    fact=(z0-2)**2*(3*z0*z0+3*z0+2)/16
    def norm(p):
        return sum(v*sum(f**j*g**(i-1-j)for j in range(i))/th for i,v in enumerate(p)if i)-fact*val(p,g)
    def last(r,P):return rho*I(r,y,o)-y0*val(P,y0)
    ky=last(pi,J[5])/val(pi,x)
    ans=[norm(pi),norm(pv),last(pv,vis)-ky*val(pv,x)]
    if extra:
        Jraw=[card(rc,i)for i in range(4)]
        E=add(add(scale(Jraw[0],G["eta"][0]/lam[0]),scale(Jraw[1],G["eta"][1]/lam[1])),
                scale(Jraw[2],G["eta"][2]/lam[2]))
        R=add(add(scale(Jraw[0],G["rho"][0]/lam[0]),scale(Jraw[1],G["rho"][1]/lam[1])),
                scale(Jraw[2],G["rho"][2]/lam[2]))
        Pstar=add(prim(nodal(old[:-1]),o),scale(K9,-o/9))[:-1]
        p=[prim([zero]*i+K5,o)for i in range(2)]
        Cw=card(old,8)
        lf=lambda P:I(mul(E,P),o,o)
        F2=I(mul(R,Pstar),o,o)
        F1=lf(Pstar)
        N=[[zero]*4 for _ in range(4)]
        ba,wa,wb=G["M"]
        N[1][0]=lam[0]*ba/lam[1]
        N[2][0]=lam[0]*wa/lam[2];N[2][1]=lam[1]*wb/lam[2]
        Q=dot(G["rho"][:2],[val(K9,a),val(K9,b)])
        Nv=[dot(v,r[:3])for r in N[:3]]
        d3=[sum(lam[j]*(o-rc[j])**3*N[j][i]for j in range(4))-lam[i]*(o-rc[i])**4/4 for i in range(3)]
        G.update(Plo=[[zero]+J[5],[zero]+vis],src=[pi,pv],ky=ky,L7=L7,eps=[e12,e13],N=N,
                   xyd=det2([val(pi,x),val(pi,y)],[val(pv,x),val(pv,y)]),
                   P0P1=[lf(p[0]),lf(p[1])],Ecw=lf(Cw),Epoly=E,Rpoly=R,
                   firsthigh=F1,secondhigh=F2-dot(G["rho"],Nv)+Q/9,
                   d3test=dot(d3,v)+13*e12/36)
        return ans,G
    return ans
