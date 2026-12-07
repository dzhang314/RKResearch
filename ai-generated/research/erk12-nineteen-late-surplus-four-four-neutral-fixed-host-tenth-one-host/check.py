"""Exact tenth, offhost repeat, one earlier host exclusion."""
if not __debug__: raise RuntimeError("Run without Python optimization.")
from itertools import combinations
from functools import reduce
p=283

def tr(a):
    a=[v%p for v in a]
    while len(a)>1 and not a[-1]: a.pop()
    return a
def add(a,b):
    return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
               for i in range(max(len(a),len(b)))])
def sc(a,c): return tr([v*c for v in a])
def sub(a,b): return add(a,sc(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
def psum(xs): return reduce(add,xs,[0])
def pprod(xs): return reduce(mul,xs,[1])
def prod(xs): return reduce(lambda a,b:a*b%p,xs,1)
def inv(x): return pow(x%p,-1,p)
def ev(a,x): return reduce(lambda v,y:(v*x+y)%p,a[::-1],0)
def hull(xs): return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def J(f): return [0]+[v*inv(i+1)%p for i,v in enumerate(f)]
def der(a): return [a[i+1]*(i+1)%p for i in range(len(a)-1)]
def divide(a,b):
    a=tr(a)
    q=[0]*max(1,len(a)-len(b)+1)
    while any(a) and len(a)>=len(b):
        d=len(a)-len(b)
        k=a[-1]*inv(b[-1])%p
        q[d]=k
        a=sub(a,[0]*d+sc(b,k))
    return tr(q),a
def rem(a,b): return divide(a,b)[1]
def gcd(a,b):
    while any(b): a,b=b,rem(a,b)
    return sc(a,inv(a[-1]))


def norm(f,E):
    n=len(E)-1
    cols=[rem([0]*j+f,E) for j in range(n)]
    B=[[cols[j][i] if i<len(cols[j]) else 0 for j in range(n)]
       for i in range(n)]
    d=1
    for i in range(n):
        k=next((j for j in range(i,n) if B[j][i]),None)
        if k is None: return 0
        if k!=i:
            B[i],B[k]=B[k],B[i]
            d=-d%p
        v=B[i][i]
        d=d*v%p
        u=inv(v)
        for j in range(i+1,n):
            f=B[j][i]*u%p
            for l in range(i,n):
                B[j][l]=(B[j][l]-f*B[i][l])%p
    return d


def setup(a,kappa,R):
    K=kappa*inv(a)%p
    P=hull(r*inv(a)%p for r in R if r not in (a,kappa))
    I=[ev(J([0]*j+P),1) for j in range(3)]
    X=[0,1]
    T=sc(X,2)
    Pt=[v*pow(2,i,p)%p for i,v in enumerate(P)]
    st=[P[0],3*P[1],8*P[2],20]
    S=add(sc(mul(st,[-I[2],2*I[1]]),-K),sc(mul(X,Pt),-I[2]))
    B=sub(mul(sc(mul([K,-2],X),I[2]),Pt),mul(T,S))
    h3=add([0,0,0,1],P)
    d0=sc([K,-2],I[2])
    Dr=mul(d0,h3)
    N0=sub(sc(Dr,2),S)
    E=sub(sub(mul(N0,N0),mul(mul([P[0],P[1]],N0),d0)),sc(mul(mul(d0,d0),h3),P[0]))
    return K,P,I,S,B,h3,d0,Dr,N0,E,st

class Bad(Exception): pass

def onecase(a,kappa,R,kind):
    K,P,I,A,B,h3,d0,Dr,N0,E,stationary=setup(a,kappa,R)
    if not I[2]:raise Bad('I2')
    if len(A)!=5 or len(h3)!=4:raise Bad(('A,h3degree',len(A),len(h3)))
    if gcd(A,h3)!=[1]:raise Bad('h3A')
    if kind=='s':
        modulus=[0,1]
    else:
        if len(E)!=9:raise Bad(('Edegree',len(E)))
        modulus=E
    Z,O,S=[0],[1],[0,1]
    n=len(modulus)-1
    norms=[]
    def red(f): return rem(f,modulus)
    def ea(a,b): return red(add(a,b))
    def es(a,b): return red(sub(a,b))
    def ec(a,c): return red(sc(a,c))
    def em(a,b): return red(mul(a,b))
    def ep(a,k): return reduce(em,[a]*k,O)
    def esum(xs): return reduce(ea,xs,Z)
    def eprod(xs): return reduce(em,xs,O)
    def pe(f,a): return reduce(lambda v,c:ea(em(v,a),[c]),f[::-1],Z)
    def req(a,name):
        v=norm(a,modulus)
        if not v:raise Bad(('unit',name))
        norms.append(v)
        return a
    def ei(a,name):
        req(a,name)
        r,s,v,u=modulus,a,Z,O
        while any(s):
            q,rr=divide(r,s)
            r,s,v,u=s,rr,u,sub(v,mul(q,u))
        assert len(r)==1 and r[0]
        ans=red(sc(v,inv(r[0])))
        assert em(a,ans)==O
        return ans
    def ed(a,b,name): return em(a,ei(b,name))
    def xt(f):
        while len(f)>1 and not any(f[-1]): f.pop()
        return f
    def xa(f,g):
        return xt([ea(f[i] if i<len(f) else Z,g[i] if i<len(g) else Z)
                   for i in range(max(len(f),len(g)))])
    def xc(f,c):return xt([em(v,c) for v in f])
    def xs(f,g):return xa(f,xc(g,[-1]))
    def xm(f,g):
        out=[Z]*(len(f)+len(g)-1)
        for i,u in enumerate(f):
            for j,v in enumerate(g):out[i+j]=ea(out[i+j],em(u,v))
        return xt(out)
    def xsum(f):return reduce(xa,f,[Z])
    def xprod(f):return reduce(xm,f,[O])
    def xe(f,a):return reduce(lambda v,c:ea(em(v,a),c),f[::-1],Z)
    def xd(f,b,name):
        q=[Z]*max(1,len(f)-len(b)+1)
        f=xt(f[:]); bi=ei(b[-1],name)
        while any(any(c) for c in f) and len(f)>=len(b):
            k=len(f)-len(b)
            v=em(f[-1],bi)
            q[k]=v
            f=xs(f,[Z]*k+xc(b,v))
        return xt(q),f
    def xhull(rs):return xprod([[ec(r,-1),O] for r in rs])
    def xder(f):return [ec(f[i],i) for i in range(1,len(f))]
    X=[Z,O]
    s=[K] if kind=='s' else S
    T=ec(s,2)
    req(s,'s'); req(es([K],T),'K-T')
    Pt=pe(P,T)
    req(Pt,'P(T)')
    if kind=='s':
        r3=ed(ec(pe(B,s),-1),pe(A,s),'A(K)')
        W3=ed(em(ep(s,3),pe(P,r3)),em(ep(r3,2),es(T,r3)),'r3^2(T-r3)')
        req(W3,'W3')
        H=xs(xc([[v] for v in P],ep(s,3)),[Z,Z,em(W3,T),ec(W3,-1)])
        H=xc(H,ei(H[-1],'H leader'))
        D2,r0=xd(H,[ec(r3,-1),O],'third root monic')
        assert r0==[Z]
    else:
        W3=req(pe(P,s),'P(s)')
        r=ed(em(s,pe(N0,s)),pe(Dr,s),'Dr')
        D2=xhull([s,r])
    assert len(D2)==3 and D2[-1]==O
    D2t=req(xe(D2,T),'D2(T)')
    si=ei(s,'s normalization')
    D2hat=xc([em(c,ep(s,j)) for j,c in enumerate(D2)],ep(si,2))
    assert len(D2hat)==3 and D2hat[-1]==O
    Pi=xc([em([v],ep(s,j)) for j,v in enumerate(P)],ei(W3,'W3 norm'))
    WT=xe(Pi,[2])
    WTi=ei(WT,'WT')
    l0=ed([-inv(3)%p],xe(D2hat,[2]),'D2hat(2)')
    l1=ed(es(ec(es(O,ec(WTi,4)),inv(3)),em(xe(xder(D2hat),[2]),l0)),
          xe(D2hat,[2]),'D2hat(2) for derivative')
    J0=xm(D2hat,[es(l0,ec(l1,2)),l1])
    Q2,rr=xd(xa(J0,[[inv(3)]]),[[-2],O],'X-2')
    assert rr==[Z],rr
    Q2=xa([[7*inv(3)%p],[-2]],Q2)
    Sarg=xa([[(-26*inv(15))%p],O,[inv(5)]],xc(Q2,[4*inv(5)%p]))
    Fd=xa([Z,Z,Z,[4*inv(3)%p],[-1],[inv(5)]],xm(Pi,Sarg))
    R8,rr=xd(Fd,xm(D2hat,[[-2],O]),'four-root hull')
    if len(R8)!=3:raise Bad(('R8degree',len(R8)))
    req(R8[-1],'R8 leader')
    # Fixed three P-pool determinant, with coefficients polynomial in X=v8
    RR=[(1-r)%p for r in R if r not in (a,kappa)]
    host=(1-kappa)%p
    PR=hull(RR)
    PRp=ev(PR,host); PRd=der(PR)
    assert host and PRp
    full=(0,1)+R
    def omega(x):
        f=hull(y for y in full if y!=x)
        return ev(J(f),1)*inv(ev(f,x))%p
    h2=host*host%p;h3r=host*h2%p
    s1=sum(RR)%p
    s2=sum(r*t for r,t in combinations(RR,2))%p
    Z2=[(h3r*(h2-host*s1+s2)-h2*PRp)%p,
        (h3r*(host-s1)+9*host*PRp)%p,(h3r-6*PRp)%p]
    A2,B2,C2=Z2[2],Z2[1],Z2[0]
    if not A2:raise Bad('tail leader')
    ys=[(1-r)*inv(a)%p for r in RR]
    cs=[]
    for r,Y in zip(RR,ys):
        v=eprod([xe(D2,[Y]),es([Y],T),
                 [omega((1-r)%p)*r*r*(r-host)**2*ev(PRd,r)%p]])
        cs.append(xc([[Y],ec(s,-1)],v))
    G=[[Z],[Z],[Z]]
    for i,j,w in ((0,1,ys[1]-ys[0]),(0,2,ys[0]-ys[2]),(1,2,ys[2]-ys[1])):
        q=mul([RR[i],-1],[RR[j],-1])
        cij=xc(xm(cs[i],cs[j]),[w])
        for k in range(3):G[k]=xa(G[k],xc(cij,[q[k]]))
    r0=xs(G[0],xc(G[2],[C2*inv(A2)%p]))
    r1=xs(G[1],xc(G[2],[B2*inv(A2)%p]))
    res=xsum([xc(xm(r0,r0),[A2]),xc(xm(r0,r1),[-B2]),xc(xm(r1,r1),[C2])])
    _,rem8=xd(res,R8,'R8 for P-gate')
    u0,u1=rem8[0],rem8[1] if len(rem8)>1 else Z
    test=esum([em(R8[2],ep(u0,2)),ec(eprod([R8[1],u0,u1]),-1),em(R8[0],ep(u1,2))])
    nn=norm(test,modulus)
    if not nn: raise Bad(('gate',rr,rem8))
    return len(norms),prod(norms),nn,A2

p=797
R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(91,237,399,561,707) and 132%p and 0 not in R and 1 not in R
out={'s':[],'other':[]}
stats=[]
for a in R:
    for kappa in R:
        if a==kappa:continue
        K,P,I,A,B,h3,d0,Dr,N0,E,st=setup(a,kappa,R)
        assert len(A)==5 and len(h3)==4 and len(E)==9
        assert gcd(A,h3)==[1]
        assert I[2] and ev(A,K)
        stats.append([I[2],A[-1],h3[-1],E[-1],ev(A,K)])
        for kind in out:out[kind].append(onecase(a,kappa,R,kind))
assert len(stats)==20
assert [prod(v[i] for v in stats) for i in range(5)]==[43,1,521,257,665]
print('mod797 all20 fixed pairs: I2, quartic A, cubic h3, degree8 E, A(K) products43,1,521,257,665; gcd(A,h3)=1')
for kind,count,nu,gate,tail in (('s',360,89,438,188),('other',300,792,173,188)):
    vals=out[kind]
    assert len(vals)==20
    assert (sum(v[0] for v in vals),prod(v[1] for v in vals),
            prod(v[2] for v in vals),prod(v[3] for v in vals))==(count,nu,gate,tail)
    print(kind+': 20 exact cases; '+str(count)+' unit norms product'+str(nu)
          +'; final nested resultant norms product'+str(gate)+'; tail leaders product'+str(tail))
