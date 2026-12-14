
# After the pinned collision checker setup prefix, before its collision loop.
# D, all clock differences, and the chronological pivot have already been paid.
def check_remaining_guards():
    y=s.Symbol('y')
    early=D0*y*y-U0*y+V0
    iq=lambda f:sum((60//(i+1))*q for (i,),q in s.Poly(f,y).terms())
    j0=iq((y-sx)*(y-sz)*early)
    jz=iq(y*(y-sx)*early)
    jx=iq(y*(y-sz)*early)
    L=iq(y*(y-sx)*(y-sz));M=iq(y*y*(y-sx)*(y-sz))
    je=s.cancel((D0*M*M-U0*M*L+V0*L*L)/D0)
    assert s.denom(je)==1 and s.Poly(je,sx,sz).total_degree()==4
    Q0,Q1,Q2,Q3,Q4=[s.cancel(q*D0) for q in tailq(sx,sz,ss,vv)]
    assert s.expand(Q0-12*(sz-sx)*jz)==0
    assert s.expand(Q4-D0*(sz-sx)**4)==0
    ell=Q1-2*(1-sz)*Q0
    r6=s.Poly(R,sz).LC()
    diff=sx*sz*(sx-sz)*V0*(D0*sx**2-U0*sx+V0)*(D0*sz**2-U0*sz+V0)*(U0**2-4*D0*V0)
    CIR='Pi=[1]\n'+'\n'.join(v for v in circuit.splitlines() if not v.startswith('print('))
    for name,T,(deg,want) in [
        ('sextic leading coefficient',r6,(66,15)),
        ('scalar x guard',(sx-1)*(2*sx-1)*(3*sx-2)*(4*sx-3),(24,19)),
        ('z=1',sz-1,(11,3)),('a or b =1',D0-U0+V0,(34,3)),
        ('origin mass',j0,(51,4)),('fourth mass',jz,(29,2)),
        ('repeated aggregate mass',jx,(39,2)),('either early mass',je,(34,5)),
        ('tail pivot l',ell,(62,1)),
    ]:
        p=s.Poly(Rp.resultant(s.Poly(T,sz,domain=Rp.domain)),sx,modulus=23)
        assert p.degree()==deg
        done=0
        for f,_ in p.factor_list()[1]:
            f=f.monic();assert f.is_irreducible
            K=FiniteExtension(f);X=K.generator
            g=gcd(put(R,K,X),put(T,K,X));h=put(D0*diff,K,X)
            while len(g)>1:
                d=gcd(g,h);assert d
                if len(d)==1:break
                g=polydivide(g,d,True)[0]
            if len(g)<=1:continue
            done+=len(g)-1
            F,Z=quotient(K,g)
            cv=lambda T:F(rem(put(T,K,X),g))
            id0=F(inverse(rem(put(D0,K,X),g),g))
            su=cv(U0)*id0;pr=cv(V0)*id0
            E,_=quadratic(F,su,pr)
            data=dict(cs=[E(0),E(0,1),E(su,-1),E(Z),E(F(X))],
                      lam=E(1),mul=mul,factorial=factorial)
            exec(CIR,data)
            assert gcd(g,gcd(data['CU'].norm().a,data['GL'].norm().a))==[K(1)]
        assert done==want
        print(name,'D-unit, separated retained z-degree',done,'all excluded',flush=True)
check_remaining_guards()
