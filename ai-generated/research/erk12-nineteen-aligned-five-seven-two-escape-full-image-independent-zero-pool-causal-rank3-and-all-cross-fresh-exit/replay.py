import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import *

def shared_half():
    import flint,itertools,math
    C=flint.fmpq_mpoly_ctx.get(['t','S','P','X']);t,S,P,X=C.gens();u=1-t
    D=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
    D5=D(X)
    J=(X-t)*(X-2*t)*(X-(2*t-1))
    H2=X*X-S*X+P;H3=(X-t)*H2;HE=J*H2
    K=(42*X**2*(1-X)**2*D5.derivative('X'))%D5
    def cx(p,j):return C.from_dict({(*k[:-1],0):v for k,v in p.to_dict().items()if k[-1]==j})
    def det(A):
        n=len(A);ans=C.constant(0)
        for p in itertools.permutations(range(n)):
            q=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
            for i,j in enumerate(p):q*=A[i][j]
            ans+=q
        return ans
    ZC=flint.fmpz_mpoly_ctx.get(['t','S','P'])
    def prim3(p):
        d=p.to_dict();den=math.lcm(*(int(x.q)for x in d.values()));a={k[:3]:int(x.p)*(den//int(x.q))for k,x in d.items()};g=math.gcd(*a.values());return ZC.from_dict({k:v//g for k,v in a.items()})
    Kf=lambda t,S,P:t*(660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20)*P**2-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S)
    A=prim3(Kf(t,S,P));B=prim3(Kf(u,2-S,1-S+P))
    cs=[HE*X**j%D5 for j in range(4)]+[K]
    F=prim3(det([[cx(c,i)for c in cs]for i in range(5)]))
    Bc=X**2*(2*t-X)*(1-X)**2*(X-(2*t-1))
    def prem(p,H):
        d=H.degrees()[-1]
        assert cx(H,d)==1
        while p and p.degrees()[-1]>=d:
            i=p.degrees()[-1]
            p-=cx(p,i)*X**(i-d)*H
        return p
    cs=[prem(D5,H3),prem(X*D5,H3),prem(Bc,H3)]
    E=prim3(det([[cx(c,i)for c in cs]for i in range(3)]))
    assert [(h.degrees(),len(h.to_dict()))for h in (A,B,F,E)] == [((5,2,2),11),((5,2,2),36),((12,4,4),195),((6,4,4),98)]
    R=A.resultant(B,'P'); Q=A.resultant(F,'P'); Z=A.resultant(E,'P')
    assert [h.degrees() for h in (R,Q,Z)]==[(20,4,0),(44,8,0),(32,8,0)]
    T=R.resultant(Q,'S');T2=R.resultant(Z,'S')
    assert T.degrees()==(336,0,0) and T2.degrees()==(272,0,0)
    assert T.gcd(T2)==2097152
    print('shared physical half: nested integer resultants degrees336,272; gcd 2097152')

def distinct_halves():
    Ns,Rf,Rr,Af,Ar=build_gates()
    C=flint.fmpz_mpoly_ctx.get(['t','u','X']);t,u,X=C.gens()
    N=[C.from_dict({(k[0],k[1],0):v for k,v in h.to_dict().items()})for h in Ns]
    Nnum=sum((h*X**i for i,h in enumerate(N)),C.constant(0))
    def K(t,a,b):
        S=a+b;P=a*b
        Dder=660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20
        return t*Dder*P**2-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S)
    Kf=K(t,1-u,X);Kr=K(u,1-t,1-X)
    RP=Kf.resultant(Kr,'X');F=Nnum.resultant(Kf,'X')
    TZ=flint.fmpz_mpoly_ctx.get(['t','u'])
    P=TZ.from_dict({k[:2]:int(v)for k,v in RP.to_dict().items()})
    G=TZ.from_dict({k[:2]:int(v)for k,v in F.to_dict().items()})
    R=P.resultant(G,'u')
    r=1-u;p=2*t;q=1-2*u
    B=lambda x:x**2*(p-x)*(1-x)**2*(x-q)
    E=(B(t)*Df(r)-B(r)*Df(t))*(t-X)*Df(X)-(B(t)*Df(X)-B(X)*Df(t))*(t-r)*Df(r)
    E,rem=divmod(E,(X-t)*(X-r)*(t-r));assert not rem
    assert P.degrees()==(14,14) and G.degrees()==(36,24) and E.degrees()==(5,5,4)
    FE=Kf.resultant(C.from_dict(E.to_dict()),'X')
    FE=TZ.from_dict({k[:2]:int(v)for k,v in FE.to_dict().items()})
    assert FE.degrees()==(30,18)
    R2=P.resultant(FE,'u')
    assert R.degrees()==(808,0) and R2.degrees()==(636,0)
    tz,uz=TZ.gens()
    gg=R.gcd(R2)
    H=528*tz**4-528*tz**3+180*tz**2-24*tz+1
    assert 40*H==Df(2*tz).derivative('t')
    q0,rem=divmod(gg,tz**56*H**8);assert not rem and q0.degrees()==(0,0) and q0
    print('distinct physical halves: nested integer resultants degrees808,636; gcd primitive t^56 H^8')
    # Quartic small factor D'(2t)/20. Exact number field gcd and guard coverage.
    fh=flint.fmpz_poly([1,-24,180,-528,528]);irred_check(fm(fh,5),5)
    mod=flint.fmpq_poly(fh)
    def tr(a):
        while a and not a[-1]:a.pop()
        return a
    def inv(a):
        g,q,_=a.xgcd(mod);assert g.degree()==0
        return (q/g[0])%mod
    def norm(a):
        a=tr(a)
        if not a:return []
        iv=inv(a[-1]);return [(b*iv)%mod for b in a]
    def qr(a,b):
        a=a[:];b=norm(b);quot=[flint.fmpq_poly([0])for _ in range(max(0,len(a)-len(b)+1))]
        while len(a)>=len(b) and a:
            c=a[-1];shift=len(a)-len(b);quot[shift]=c
            for k,q in enumerate(b):a[k+shift]=(a[k+shift]-c*q)%mod
            tr(a)
        return tr(quot),a
    def gcd(a,b):
        a=norm(a);b=norm(b)
        while b:a,b=b,norm(qr(a,b)[1])
        return norm(a)
    def evalp(mpoly):
        grouped=[{}for _ in range(mpoly.degrees()[1]+1)]
        for (i,j),v in mpoly.to_dict().items():grouped[j][i]=int(v)
        return tr([flint.fmpq_poly([d.get(i,0)for i in range(max(d,default=0)+1)])%mod for d in grouped])
    rootg=gcd(evalp(P),evalp(G))
    assert len(rootg)-1==2
    d=[(rootg[i]*i)%mod for i in range(1,len(rootg))];rep=gcd(rootg,d);rad,rr=qr(rootg,rep);assert not rr;rad=norm(rad)
    assert len(rad)-1==1
    tz,uz=TZ.gens()
    guards=tz*uz*(tz+uz-1)*(2*tz+2*uz-1)*(tz+2*uz-1)*(2*tz+uz-1)*Df(tz)*Df(2*tz)*Df(uz)*Df(2*uz)
    g=gcd(rad,evalp(guards));assert g==rad
    print('Dprime quartic irreducible modulo5; exact u gcd degree2, radical degree1 contained in nonzero early guard')

def pairing():
    B=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)])
    assert B.det()==flint.fmpq(1,2951204578172928000000)
    I=B.inv()
    assert I==flint.fmpq_mat([[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]])
    print('anchored 5x5 J pairing invertible; exact inverse checked')
shared_half()
distinct_halves()
pairing()
print('both-fresh all-three singleton-overlap excluded; every remaining independent zero-pool chart has rank3 G_A')
