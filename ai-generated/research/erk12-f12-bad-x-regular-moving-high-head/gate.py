"""Generic exact coefficients of the five original earlier-contact old equations."""
from itertools import permutations

def gate(Z,O,geom,nz=lambda x:x):
    rho,x,y,h,sig=geom
    th=O*17/5
    r=lambda n,d=1:(O*n)/d
    def pad(a,n):return list(a)+[Z]*(n-len(a))
    def add(a,b):
        n=max(len(a),len(b))
        return [x+y for x,y in zip(pad(a,n),pad(b,n),strict=True)]
    def scale(a,s):return [s*v for v in a]
    def mul(a,b):
        c=[Z]*(len(a)+len(b)-1)
        for i,x0 in enumerate(a):
            for j,y0 in enumerate(b):c[i+j]+=x0*y0
        return c
    def pol(w):
        c=[O]
        for s in w:c=mul(c,[-s,O])
        return c
    def v(a,x0):
        s=Z
        for c in reversed(a):s=s*x0+c
        return s
    def J(p):return [Z]+[c/(i+1)for i,c in enumerate(p)]
    def I(p,x0=O):return v(J(p),x0)
    def det(A):
        n=len(A);out=Z
        for t in permutations(range(n)):
            s=O if sum(t[i]>t[j]for i in range(n)for j in range(i+1,n))%2==0 else -O
            for k in range(n):s*=A[k][t[k]]
            out+=s
        return out
    def sol(A,b):
        d=nz(det(A));n=len(A)
        return [det([[b[i]if j==k else A[i][j]for j in range(n)]for i in range(n)])/d for k in range(n)]
    def lin(c,p):
        q=[Z]
        for x0,v0 in zip(c,p,strict=True):q=add(q,scale(v0,x0))
        return q
    def lagrange(ab,p):
        return lin(p,[scale(pol(y0 for i,y0 in enumerate(ab)if i!=k),
                          O/nz(v(pol(y0 for i,y0 in enumerate(ab)if i!=k),q)))for k,q in enumerate(ab)])
    def flip(p):
        b=[Z];base=[O]
        for s in p:
            b=add(b,scale(base,s))
            base=mul(base,[O,-O])
        return b
    def Drev(a):
        t=flip(a)
        return flip([Z]+[v0/(j+2)for j,v0 in enumerate(t)])
    def ip(a,b):return I(mul([Z,O,-O],mul(a,b)))
    J5=[r(-1,132),r(5,33),r(-10,11),r(25,11),r(-5,2),O]
    B0=pol([Z,O,sig])
    b=[pad([Z]*j+B0,6)for j in range(3)]
    f=(12*th**2-45*th+40)/nz(15*(th-2)**2);b0=2/nz(th);q0=th*f
    wt=q0**3*(3*q0**2-15*q0+20)/16
    Lam=lambda p:v(p,f)-wt*v(p,b0)
    g=[Lam(p) for p in b]
    B=[add(b[i],scale(b[0],-g[i]/nz(g[0])))for i in (1,2)]
    sj=[Z,O,sig,x,y]
    old=[q*rho for q in sj]+[h]
    K5=pol(old[:5]);R4=K5[1:];K6=mul([-h,O],K5);U5=K6[1:]
    B4=add(U5,scale(J5,-O))[:5]
    Lh=scale(add(J(K5)[1:],scale(U5,-r(1,6)))[:5],O/nz(v(K5,h)))
    S=sol([[I(p,q)for p in B]for q in (O,sig)],[-v(J5,rho),-sig*v(J5,rho*sig)])
    Pstar=lin(S,B)
    k=nz(v(Pstar,x));l=v(Pstar,y)
    tap=(I(Pstar,y)+y*v(J5,rho*y))/k
    p0=lin(sol([[v(p,q)for p in B]for q in (x,y)],[O,Z]),B)
    p1=lin(sol([[v(p,q)for p in B]for q in (x,y)],[Z,O]),B)
    hy0=r(1,7);hx0=(h*v(J5,h)-hy0*l)/k
    Lx=lagrange(old[1:],[I(p0,q)/nz(q)for q in sj[1:4]]
                        +[(I(p0,y)-tap)/nz(y),-hx0/nz(h)])
    Ly=lagrange(old[1:],[I(p1,q)/nz(q)for q in sj[1:5]]+[-hy0/nz(h)])
    test=[B4,mul(B4,[O,-O]),Lh]
    M=[[ip(t,[Z]*i+[O])for i in range(4)]for t in test]
    V=sol([p[:3]for p in M],[-p[3]for p in M])+[O]
    Vd=Drev(V)
    rH=ip(R4,V)
    shift=ip(Ly,V)/nz(rH)
    hy=hy0+v(K5,h)*shift
    hx=(h*v(J5,h)-hy*l)/k
    Lx1=add(Lx,scale(R4,shift*l/k))
    Ly1=add(Ly,scale(R4,-shift))
    z=old[3];Rx=pol([old[1],old[2],old[4],h])
    contact=v(Vd,z)*ip(Rx,V)-v(V,z)*ip(Rx,Vd)
    gates=[I(Pstar,x)+x*v(J5,z),ip(Ly,mul([-h,O],V)),ip(B4,Vd),ip(Ly,Vd),contact]
    return gates,dict(old=old,B4=B4,Lx=Lx1,Ly=Ly1,Lh=Lh,JD0=b[0],Theta=th,f=f,W=wt,B0=b0,hx=hx,hy=hy,tap=tap,V=V,DV=Vd,
                K5=K5,K6=K6,Px=p0,Py=p1,star=Pstar,k=k,l=l,det=det([q[:3]for q in M]),
                rH=rH,contact=contact,source0=B[0],source1=B[1],Rx=Rx,R4=R4,ip=ip,I=I,v=v,add=add,scale=scale)
