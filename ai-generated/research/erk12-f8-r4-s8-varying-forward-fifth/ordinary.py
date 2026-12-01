"""Finite two-variable scalar fibre scout, with literal nonmatched fifth."""
import sympy as s
from flint import nmod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from nodal import det
from varying import scalar

def mod_poly(f,p,k,C):
    def fn(v):
        a=0
        for c in v.to_list():
            c=s.Rational(c)
            assert int(c.q)%p
            a=(a*k+int(c.p)*pow(int(c.q),-1,p))%p
        return a
    return C.from_dict({e:fn(v)for e,v in f.items()})

def mp_data(p,k):
    R,l,h,K,y,F,D,N,JJ,BB,JL,BL,J=scalar()
    C=nmod_mpoly_ctx.get(('ell','h'),p)
    return C,[mod_poly(q,p,k,C)for q in [F,J,D,JJ,BB,*N]]

def fourth_data(k,l,b,K,P):
    y=P.gen()
    k=K(k)
    t=l/(l+1)
    nu=2*k/3
    w=nu*t
    rho=(1+l)*b
    ys=[rho,l*rho,t*rho,w*rho]
    nn=1
    for j in ys: nn*=y-j
    def integ(f):
        return sum(f[i]/(i+2) for i in range(f.degree()+1))
    ms=[integ(nn*y**i)for i in range(7)]
    M=[[ms[i+j]for j in range(3)]for i in range(3)]
    D=det(M)
    assert not D.is_zero()
    z=[det([[(-ms[i+3] if j==u else M[i][j])for j in range(3)]for i in range(3)])for u in range(3)]
    HH=D*y**3+sum(v*y**i for i,v in enumerate(z))
    assert all(integ(nn*HH*y**i).is_zero() for i in range(4))
    Q=nn*HH
    def kind(q,X):
        return sum(q[j]*sum(X**i/K(j+1-i) for i in range(j)) for j in range(1,q.degree()+1))
    Ns=[kind(Q,P(v)).constant_coefficient() for v in ys]
    return y,t,w,rho,ys,HH,Q,kind,Ns,D

def fifth(l,b,k,s,K,P,DN,NN):
    y,t,w,rho,ys,HH,Q,kind,Ns,D=fourth_data(k,l,b,K,P)
    assert D==DN and all(a==b for a,b in zip(Ns,NN,strict=True))
    rr=(2*l+1)/(1+l)**3
    c=-l*l*(l+2)/(2*l+1)
    k=K(k)
    q=40*(l+K(1)/2)*(l*l+12*l/5+1)/(3*(4+k)*(1+l)**3*(l*l+(23+4*k)*l/13+1))
    yvals=[l,t,w,K(1)]
    vals=[-c,-c*rr,-c*q,K(1)]
    g=P.zero()
    for i,u in enumerate(yvals):
        term=P(vals[i])
        for j,v in enumerate(yvals):
            if i!=j: term*= (y-v)/(u-v)
        g+=term
    f=y*g
    assert all(f(v)==v*a for v,a in zip(yvals,vals,strict=True))
    If=P([K(0)]+[f[i]/(i+1) for i in range(f.degree()+1)])
    lag0=(y-t)*(y-1)/((l-t)*(l-1))
    lag1=(y-l)*(y-1)/((t-l)*(t-1))
    lag2=(y-l)*(y-t)/((1-l)*(1-t))
    V=lag0*If(l)+lag1*If(t)/rr-c*lag2*If(K(1))
    Y=rho*y
    HHn=P([HH[i]*rho**i for i in range(4)])
    DW=(1-Y)*(s-Y)*kind(Q,Y)
    D1=(1-ys[1])*(s-ys[1])*Ns[1]
    RW=DW*If-D1*V
    return HHn, RW

def check_regular(p,k,regular,F,J,D,Sl,Bl,N):
    # All factors of the exact monic regular polynomial are accounted
    # for by field composition. There is no residue-field guard trimming.
    count=0
    for L,multiplicity in regular.factor()[1]:
        assert multiplicity==1
        n=L.degrees()[0]
        ds=L.to_dict()
        lk=fmpz_mod_poly_ctx(p)([ds.get((i,0),0) for i in range(n+1)])
        K=fq_default_ctx(modulus=lk,var='L',fq_type='FQ_NMOD')
        P=fq_default_poly_ctx(K)
        l=K.gen()
        nu=2*K(k)/3
        guards=[l,l+1,l-1,2*l+1,l+1-nu,(nu-1)*l-1,
                13*l*l+(23+4*K(k))*l+13,5*l*l+12*l+5]
        assert not any(x.is_zero() for x in guards)
        powers=[K.one()]
        for _ in range(max(x.degrees()[0] for x in [F,J,D,Sl,Bl,*N])):
            powers.append(powers[-1]*l)
        def specialize(f):
            co=[K.zero() for _ in range(f.degrees()[1]+1)]
            for (i,j),a in f.to_dict().items():co[j]+=int(a)*powers[i]
            return P(co)
        FX,JX,DX,SX,BX,*NX=map(specialize,[F,J,D,Sl,Bl,*N])
        assert FX.degree()==16
        g=FX.gcd(JX)
        assert g.degree()==1
        b=-g[0]/g[1]
        assert FX(b).is_zero() and JX(b).is_zero()
        assert not DX(b).is_zero() and not SX(b).is_zero()
        assert all(not q(b).is_zero() for q in NX)
        s0=BX(b)/SX(b)
        rho=(l+1)*b
        assert not s0.is_zero() and not (1-s0).is_zero()
        assert all(not (y*(1-y)*(s0-y)).is_zero() for y in [rho,rho*l,l*b,nu*l*b])
        H,F5=fifth(l,b,k,s0,K,P,DX(b),[f(b)for f in NX])
        assert H.degree()==3 and H.gcd(F5).degree()==0
        count+=n
        print('  degree',n,'unique h; original Delta, slope, rho units; zero fifth gcd')
    assert count==regular.degrees()[0]==164
    print('complete regular degree',count)
