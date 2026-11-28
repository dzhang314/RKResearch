"""Full literal early Gauss chart replay in both actual contacts."""
from exact_gauss import *
def local_short(p,t0,u0,g0,w0,side):
    N=nmod_mpoly_ctx.get(('z','s'),p)
    z,s0=N.gens()
    A0,B0=(2+2*t0)%p,(2-2*t0)%p
    aa,bb=g0*A0%p,g0*B0%p
    x0,c0=(1-g0)%p,(1-g0-g0*u0)%p
    cx=(x0-aa,x0-bb,c0-aa,c0-bb)
    assert g0!=0 and all(v%p!=0 for v in cx)
    E=(s0-A0,s0-B0,x0-g0*s0,c0-g0*s0)
    def at(F):return sp(F,N,p,t0,u0,g0)
    x,y=[at(f) for f in geometric()]
    assert x.degrees()==y.degrees()==(0,0)
    d2=int(x.to_dict()[0,0]);d1=int(y.to_dict()[0,0])
    assert d2!=0
    MM=[[at(f) for f in u] for u in fourth_row('star')]
    m0=[raw_det(*[MM[i] for i in I]) for I in combinations(range(4),3)]
    vectors=(
      (4,2,2,1,1,1,1,1,1),
      (4,1,1,1,1,0,0,1,0),
      (7,3,3,2,2,0,0,2,0),
      (7,3,3,1,1,1,1,1,1))
    factors0=(g0,*E[:2],*cx,*E[2:])
    DD=[]
    for F,ee in zip(m0,vectors):
        h=N.constant(1)
        for q,e in zip(factors0,ee):h*=q**e
        X,rem=divmod(F,h); assert not rem
        DD.append(X)
    assert [F.degrees()[0] for F in DD]==[3,4,4,4]
    FF=[uni(DD[0].resultant(DD[i],0),p) for i in (1,2,3)]
    assert FF[0].degree()==68
    F0,P24,den=original(side)
    rproj=lambda v:Fmod(v,p,t0,u0,w0)
    e0,e1=map(rproj,(F0,P24))
    assert all(a%p for a in den)
    assert e0.degree()==68 and e1.degree()==24
    def mon(F):return F*pow(int(F.leading_coefficient()),-1,p)
    assert mon(e0)==mon(FF[0])
    WW=e1.gcd(FF[1]).gcd(FF[2])

    assert WW.degree()==20
    fs=factors(WW)
    for f,e in fs:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='s')
        P=fq_default_poly_ctx(K);S=K.gen();Y=-S-K(d1)/K(d2)
        X=P.gen()
        def kpoly(F):
            y=[K(0)]*(F.degrees()[0]+1)
            for (i,j),v in F.to_dict().items():y[i]+=K(int(v))*S**j
            return P(y)
        A,B,G,Cx,Xx=map(K,(A0,B0,g0,c0,x0))
        a,b,q,w=G*A,G*B,G*S,G*Y
        ps=(a,b,q,w,Cx,Xx)
        H=lambda t:(-t**3+9*t*t-18*t+6)/8
        h0,h1,h4,h5=H(A),H(B),H(S),H(Y)
        guards=tuple(i!=j for k,i in enumerate(ps) for j in ps[k+1:])+(h0!=0,h1!=0,h4!=0,h5!=0,)
        assert all(guards)
        Df=list(map(kpoly,DD))
        assert Df[0].degree()==3 or any(V.degree()==4 for V in Df[1:])
        vv=[a,b,q,Xx]
        V=K(1)
        for i,j in combinations(range(4),2):V*=vv[j]-vv[i]
        C0=G*G*(B-A)*(S-A)*(S-B)
        D0=C0*h4
        base=[[kpoly(v) for v in row] for row in MM]
        l4=lambda v:sum(K(mod(g,p))*v**i for i,g in enumerate(L4))
        l3=lambda v:sum(K(mod(g,p))*v**i for i,g in enumerate(L3))
        row=[[],[]]
        for I in range(3):
            bS=lambda s:l4(s)*(s if I==0 else -1) if I<2 else l3(s)
            Sa,Sb,Sq=[bS(v) for v in (a,b,q)]
            def F(v):
                return ((S-B)*h4*Sa*(v-b)*(v-q)/h0-(S-A)*h4*Sb*(v-a)*(v-q)/h1+(B-A)*Sq*(v-a)*(v-b))
            RE=P(0)
            for j,v in enumerate(vv):
                aa=K(1)
                for k,v0 in enumerate(vv):
                    if k!=j:aa*= (w-v0)/(v-v0)
                Rv= [-(D0/h0)**2*Sa*l4(a),-(D0/h1)**2*Sb*l4(b),-C0**2*Sq*l4(q),-X*F(Xx)*l4(Xx)][j]
                RE+=V*aa*Rv
            row[0].append(P(D0*bS(w)-h5*F(w)))
            row[1].append(V*D0*F(w)*l4(w)+h5*RE)
        full=base+row
        U=P(0)
        for Z0 in Df:U=U.gcd(Z0)
        for ii in combinations(range(len(full)),3):
            U=U.gcd(raw_det(*[full[i] for i in ii]))
            if U==1:break
        assert U==1
    print('complete star Gauss mode',p,t0,u0,side,w0,'all s factors',
          [(f.degree(),e) for f,e in fs],flush=True)
    return len(fs)

def Fmod(F,p,t,u,w):
    D=[0]*(F.degrees()[3]+1)
    for (i,j,k,l,m),v in F.to_dict().items():
        assert not m
        D[l]=(D[l]+mod(v,p)*pow(70*w,i,p)*pow(2*t,j,p)*pow(u,k,p))%p
    return nmod_poly(D,p)


if __name__=='__main__':
    from flint import fmpq_poly
    now=monotonic()
    p=977;x=754;ts=(871,106);omegas=(919,821,157,59)
    q2=fmpq_poly([-1,0,2]);q3=fmpq_poly([2,-1,-4,1])
    assert q2.factor()[1]==[(q2,1)] and q3.factor()[1]==[(q3,1)]
    assert fmpz(p).is_prime()
    assert (x**3-4*x*x-x+2)%p==0 and (3*x*x-8*x-1)%p!=0
    assert sorted(roots([-1,0,2],p))==sorted(ts)
    assert sorted(roots([1,-20,90,-140,70],p))==sorted(omegas)
    count=0
    for t in ts:
        for i,side in enumerate((2+2*t,2-2*t)):
            assert side%p!=0
            for w in omegas:
                count+=local_short(p,t,x,w*pow(side,-1,p)%p,w,i)
    assert count==120
    print('Complete early-Gauss cubic-nonzero star exclusion:',count,
          'literal s fields; elapsed',monotonic()-now,flush=True)
