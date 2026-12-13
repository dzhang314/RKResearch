"""Check the two affine row-five equations at all five clean Gauss nodes."""
if not __debug__:
    raise RuntimeError('Run without Python optimization')


def check(p):
    assert p > 10 and all(p % n for n in range(2,p))

    def pol(f):
        f = [x % p for x in f]
        while len(f) > 1 and f[-1] == 0:
            f.pop()
        return f

    def inv(x):
        return pow(x % p,-1,p)

    def ev(f,x):
        y = 0
        for a in reversed(f):
            y = (x*y+a) % p
        return y

    def add(f,g):
        n = max(len(f),len(g))
        return pol([(f+[0]*n)[i]+(g+[0]*n)[i] for i in range(n)])

    def sm(a,f):
        return pol([a*b for b in f])

    def sub(f,g):
        return add(f,sm(-1,g))

    def mul(f,g):
        out = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                out[i+j] += a*b
        return pol(out)

    def div(f,g):
        f,g = pol(f),pol(g)
        assert g != [0]
        q = [0]*max(1,len(f)-len(g)+1)
        while f != [0] and len(f) >= len(g):
            i = len(f)-len(g)
            q[i] = f[-1]*inv(g[-1]) % p
            f = sub(f,[0]*i+sm(q[i],g))
        return pol(q),f

    def comp(f,g):
        out = [0]
        for a in reversed(f):
            out = add(mul(out,g),[a])
        return out

    L5 = pol([-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1])
    nodes = [a for a in range(p) if ev(L5,a) == 0]
    assert len(nodes) == 5
    print('split prime',p)
    for a in nodes:
        r0,rem = div(L5,[-a,1])
        assert rem == [0] and ev(r0,a)
        gamma = sum(c*inv(i+1) for i,c in enumerate(r0))*inv(2*ev(r0,a)) % p
        assert gamma
        xstar,s = (a*inv(gamma)-1)%p,(inv(gamma)-2)%p
        r,kappa = comp(r0,[gamma,gamma]),[1,2,-1]
        R0,R1 = (div(r,kappa)[1]+[0])[:2]
        assert R0
        v = (2-R1*inv(R0)) % p
        p0 = pol([0,-R0*v,R0])
        H0,rem = div(sub(r,p0),kappa)
        assert rem == [0] and len(H0) <= 3

        def M(f):
            return (sum(c*inv(i+1)*(pow(xstar,i+1,p)-pow(-1,i+1,p))
                        for i,c in enumerate(f))-ev(f,xstar)) % p

        assert M(r) == 0
        alphaf = mul(kappa,[-s,1])
        alpha = M(alphaf)
        assert alpha
        t = M([0]+alphaf)*inv(alpha) % p
        assert (t-s)%p
        xi = (1-(t-s)*M(kappa)*inv(alpha)) % p
        ks,kt = ev(kappa,s),ev(kappa,t)
        lam_s,lam_t = (ks*(s-4)+4*s)%p,(kt*(t-4)+4*t)%p
        assert s and lam_s and xi
        psi = xi*lam_s % p
        qs = ((s-4)*ev(p0,s)-4*s*ev(H0,s))*inv(4*s*lam_s) % p

        Ds,Dt = pol([4*s,s-4]),pol([4*t,t-4])
        V = sub([0,psi],sm(kt,Ds))
        p5 = sub(sm(ev(r,t),Ds),sm(psi,add([ev(p0,t),ev(H0,t)],sm(qs,V))))
        e5 = sub(sm((4-s)*lam_s,sub(sm(psi,Dt),sm(lam_t,Ds))),
                 sm(6*(psi-lam_s),V))
        assert len(p5) <= 2 and len(e5) <= 2
        p5, e5 = (p5+[0])[:2],(e5+[0])[:2]
        det = (p5[0]*e5[1]-p5[1]*e5[0]) % p
        assert det
        print(' a=%4d s=%4d t=%4d alpha=%4d det=%4d' % (a,s,t,alpha,det))


for prime in (313,1997):
    check(prime)
print('PASS: the two affine equations are incompatible at all ten split reductions.')
