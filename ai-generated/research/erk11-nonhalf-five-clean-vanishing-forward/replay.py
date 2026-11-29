import projection as c
assert __debug__
import flint
from flint import arb, fmpq
F=flint.fmpq
flint.ctx.prec=512
allroots=c.N.p.complex_roots()
rr=[]
for z,m in allroots:
    assert m==1
    if z.imag.is_zero():rr.append(z.real)
    else: assert z.imag>0 or z.imag<0
rr.sort(key=lambda z:z.mid())
assert all(x<y for x,y in zip(rr,rr[1:]))
assert len(allroots)==276 and len(rr)==20
assert all(not a.overlaps(b) for i,(a,_) in enumerate(allroots) for b,_ in allroots[i+1:])
print("Exhaustive directed root isolation: 276 complex roots, exactly 20 real.")
def sign(z):return int(z>0)-int(z<0)
def both(K):
    # Recompute roots and weights from their actual local formulas to
    # avoid long expanded rational-polynomial ball dependencies.
    r=(K+150/K-20)/6
    y=4-K/10-25/K
    assert sign(K) and sign(r) and sign(y) and sign(6*r-10)
    t=2+15*y/(2*(6*r-10))
    assert sign(t) and sign(t-1) and sign(t-2)
    s,th=3*r/4,1-y
    Q=[3*r*r/10,-6*r/5,arb(1)]
    B=[arb(1)]
    for z in (arb(0),arb(1),th,r,s):
        B=[-z*B[0]]+[B[i-1]-z*B[i] for i in range(1,len(B))]+[B[-1]]
    C=[arb(0)]*8
    for i,v in enumerate(B):
        for j,w in enumerate(Q):C[i+j]+=v*w
    m=[sum(a/(i+j+1) for i,a in enumerate(C)) for j in range(4)]
    d=m[0]*m[2]-m[1]*m[1]
    assert sign(d)
    sig=(m[0]*m[3]-m[1]*m[2])/d
    tau=(m[1]*m[3]-m[2]*m[2])/d
    disc=sig*sig-4*tau
    if disc<0:return "no real v"
    assert disc>0
    q=(arb(6).sqrt()+6)/10
    z1,z2=q*r,(arb(6)/5-q)*r
    def info(U,V):
        xs=[arb(0),r,s,U,V,th,arb(1),z1,z2]
        dif=[xs[i]-xs[j] for i in range(9) for j in range(i)]
        if not all(sign(a) for a in dif):
            return "unresolved coincident"
        weights=[]
        Kx=[]
        for i,x in enumerate(xs):
            B=[arb(1)];h=arb(1)
            for j,v in enumerate(xs):
                if j==i:continue
                h*=x-v
                B=[-v*B[0]]+[B[t-1]-v*B[t] for t in range(1,len(B))]+[B[-1]]
            q=sum(v/(j+1) for j,v in enumerate(B))
            Kx.append(q)
            weights.append(q/h)
        if not all(sign(w) for w in weights):return "unresolved zero weight"
        N=sum(w<0 for w in weights)
        if N not in (1,2):return f"inertia {N}"
        def I(j,x):
            return sum(w*x**(j+i+1)/(i+j+1) for i,w in enumerate(Q))
        def J(j,x):return I(j,1)-I(j,x)
        gth=J(0,th)-J(2,th)
        gv=(th+1)*J(1,V)-th*J(0,V)-J(2,V)
        A=Kx[5]*gth/(1-th)
        B=(Kx[4]*gv/(1-V)-A)/(V-th)
        G=[(1-x)*(A+B*(x-th))/q for x,q in zip(xs,Kx)]
        nn=sum(w*g*g for w,g in zip(weights,G))
        b0=weights[0];br=b0*(1-36*b0)
        v=br*nn-b0*b0*G[0]*G[0]
        if sign(v):return "wrong quadratic root"
        if N==1 and br<0 or N==2 and br>0:return "origin threshold"
        if N==1 and nn<0 or N==2 and nn>0:return "adjoint sign"
        assert sign(br) and sign(nn)
        return N
    v1=(sig-disc.sqrt())/2;v2=(sig+disc.sqrt())/2
    return info(v1,v2),info(v2,v1)
for i,k in enumerate(rr,1):
    a,b=both(k)
    # The quadratic has two distinct real roots. The exact norm equation
    # ensures the product of the two determinants is zero. A strict
    # rejection of one candidate proves that the other is a true zero.
    assert ((a=="wrong quadratic root" and b in (1,2)) or
            (b=="wrong quadratic root" and a in (1,2)))
    print(f"{i:02}: k in {k.str(16)}; "
          f"{'lower' if a=='wrong quadratic root' else 'upper'} v retained; "
          f"negative count {b if a=='wrong quadratic root' else a}.")
print("Finite continuation: 20 real width charts pass this projection and inertia; not a tableau existence or exclusion.")
