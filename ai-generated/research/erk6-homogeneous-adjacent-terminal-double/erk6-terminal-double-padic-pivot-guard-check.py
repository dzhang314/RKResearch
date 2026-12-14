
# After the pinned collision checker setup prefix (before `for label,H,case,`).
# Finite D-unit, distinct-clock chart only.  H/[ab(a-b)] = 7200 (x+z-a) nu.
# The centered-cube pole argument in the collision note gives nu integral.
def run_pivot_guard():
    e=D0*(sx+sz)**2-U0*(sx+sz)+V0
    p=s.Poly(Rp.resultant(s.Poly(e,sz,domain=Rp.domain)),sx,modulus=23)
    assert p.degree()==64
    H=env['H'].exquo(co)
    done=[]
    for f,_ in p.factor_list()[1]:
        f=f.monic();assert f.is_irreducible
        K=FiniteExtension(f);X=K.generator
        g=gcd(put(R,K,X),put(e,K,X));dv=put(D0,K,X)
        while len(g)>1:
            d=gcd(g,dv);assert d
            if len(d)==1:break
            g=polydivide(g,d,True)[0]
        if len(g)<=1:continue
        assert len(g)==2
        F,Z=quotient(K,g);X0=F(X)
        a=X0+Z; b=F(rem(put(U0,K,X),g))*F(inverse(rem(dv,g),g))-a
        r=sum(int(v)*a**i*b**j*Z**k*X0**l for (i,j,k,l),v in H.items())
        assert gcd(g,r.a)==[K(1)]
        done.append(f.degree())
    assert sorted(done)==[4,5,11,26]
    print("all unit-D chronological-pivot fibers ruled out, x degrees",sorted(done),flush=True)
run_pivot_guard()
