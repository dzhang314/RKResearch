"""Complete normal arithmetic actual-sixth silent-eighth scalar exclusion."""
from check_regular_finite import project,mod2
from regular_model import model,C,Q
from silent_model import silent_model
from head_verified import exact_head,check_locator,asg,coords
from flint import nmod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from functools import reduce
from collections import Counter
from sys import argv
from hashlib import sha256
import gzip,json

PROOF_PRIME=1009
RESIDUE_T=285

def complete(P):
    R=P**0
    fac=P.factor()[1]
    for f,e in fac:R*=f**e
    assert R==P
    return fac

def monic(P):
    return P*pow(int(P.leading_coefficient()),-1,P.modulus())

def norm_branch(R,N,U):
    head,_,carry=project()
    Q4,A,B,*_=carry
    Q4j,T,_,data,_=silent_model()
    assert Q4j==Q4
    E,H,*_=data
    p=PROOF_PRIME
    M=nmod_mpoly_ctx.get(("r","gamma","s","y"),p,ordering="lex")
    mod=lambda z:mod2(z,p,RESIDUE_T,M)
    S0,S1=map(mod,head)
    q,t=map(mod,(Q4,T))
    G,_,NA,_,_,Lr,*_=model()[2]
    g,na,lr=map(mod,(G,NA,Lr))
    assert q.degrees()[2]==2 and t.degrees()[2]==18
    # Exact divisor identity from the previously verified silent-pair packet.
    # Its denominator is primitive at this place, so the exact quotient is integral.
    S8,err=divmod(q.resultant(t,2),g**24*na**2)
    assert not err
    assert [z.degrees() for z in (S0,S1,S8)]==[(30,59,0,0),(37,81,0,0),(98,194,0,0)]
    u,v,w=map(lambda z:asg(mod(z),p),(R,N,U))
    assert [a.degree() for a in (u,v,w)]==[3721,12,3697]
    assert u==v*v*w and w.gcd(v)==1
    aux=[asg(Z.resultant(S8,0),p) for Z in (S0,S1)]
    assert [z.degree() for z in aux]==[10882,14052]
    common=u.gcd(aux[0]).gcd(aux[1])
    assert common.degree()==168
    vm=monic(v)
    H0,rem=divmod(common,vm*vm)
    assert not rem and H0.degree()==144 and H0.gcd(vm)==1
    assert sorted((z.degree(),e) for z,e in complete(vm))==[(6,1),(6,1)]
    assert sorted((z.degree(),e) for z,e in complete(H0))==[
        (1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(4,1),(4,1),(14,1),(38,1),(74,1)]
    print("p1009 common gamma degree168 = exact Gauss locator reduction squared times 144",
          flush=True)
    rows=tuple(map(mod,model()[1]))
    return (S0,S1,S8),tuple(map(mod,(Q4,A,B,T))),rows,lr,tuple(map(mod,H)),vm,H0

def tail_full(K,W,g,r,s,y,coeffs):
    X=W.gen()
    t=K(RESIDUE_T)
    a,b=2+2*t,3+4*t
    x=K(1)-g
    E=W(1)
    for c in (g*a,g*b,g*s,g*y,x):
        E*=X-c
    H=W(coeffs)
    h3,h4=H[3],H[4]
    Hr=H(r)
    def I(f,j):
        return sum((f[k]/(k+j+1) for k in range(f.degree()+1)),K(0))
    beta=I(H,0)
    def J(f,j):
        return Hr*I(f,j)-beta*f(r)*r**j
    j0,j1,j2,j3,j4=[J(E,j) for j in range(5)]
    m4,m5=J(H,4),J(H,5)
    m=((j0,j1,j2),(h4*j1,h4*j2,h4*j3-m4),
       (h3*j1+h4*j2,h3*j2+h4*j3-m4,h3*j3+h4*j4-E[4]*m4-m5))
    a,b,c=m
    det=sum((a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
             for i in range(3)),K(0))
    assert det!=0
    P=h4*(j0*j2-j1*j1)
    z=m4-h4*j3
    q=W([-h4*j2*j2-j1*z,j0*z+h4*j1*j2,P])
    c=x-g*X
    gap=1+2*X-X*X
    hc,hx=H(c),H(x)
    rear,err=divmod((X-2)*hc-(2*X+gap*(X-2))*hx,X)
    assert not err
    end=hc*E(c)*q.derivative()(c)-hx*E.derivative()(x)*q(x)
    got=(q(c),rear,end)
    assert [v.degree() for v in got]==[2,4,10]
    assert reduce(lambda a,b:a.gcd(b),got)==1

def local(R,N,U):
    S,ss,rows,Lr,H,gauss,reg=norm_branch(R,N,U)
    Q4,A,B,T=ss
    Q5,P5,G,F,L6,T6,F0,F1,A5,T5=rows
    pool=(*S,*ss,*rows,Lr,*H)
    tally=Counter()
    for typ,m in [(0,k) for k,e in complete(gauss)]+[(1,k) for k,e in complete(reg)]:
        p=PROOF_PRIME
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(
            [int(v) for v in m.coeffs()]),var="g")
        W=fq_default_poly_ctx(K)
        gg=K.gen()
        gp=[gg**j for j in range(max(f.degrees()[1] for f in pool)+1)]
        def read_r(U):
            z=[K(0)]*(U.degrees()[0]+1)
            for (i,j,k,l),v in U.to_dict().items():
                assert k==l==0
                z[i]+=int(v)*gp[j]
            return W(z)
        eff=list(map(read_r,S))
        D=reduce(lambda a,b:a.gcd(b),eff)
        # In particular S0 has a unit leading coefficient of its actual degree.
        assert [f.degree() for f in eff]==[30,37,98] and D.degree()==1
        rr=-D[0]/D[1]
        if typ==0:
            V=eff[0].gcd(read_r(Lr))
            assert V==D
            assert reduce(lambda a,b:a.gcd(b),[eff[0]//V,*eff[1:]])==1
            tally[("exact Gauss guard",m.degree())]+=1
            continue
        rp=[rr**i for i in range(max(f.degrees()[0] for f in pool)+1)]
        def read_s(U):
            z=[K(0)]*(U.degrees()[2]+1)
            for (i,j,k,l),v in U.to_dict().items():
                assert l==0
                z[k]+=int(v)*gp[j]*rp[i]
            return W(z)
        effs=list(map(read_s,(Q4,A,B,T)))
        d=reduce(lambda a,b:a.gcd(b),effs)
        # Q4 at integral gamma and r makes the actual s integral.
        assert [f.degree() for f in effs]==[2,9,7,18] and d.degree()==1
        ss=-d[0]/d[1]
        sp=[ss**i for i in range(max(f.degrees()[2] for f in pool)+1)]
        def read_y(U):
            z=[K(0)]*(U.degrees()[3]+1)
            for (i,j,k,l),v in U.to_dict().items():
                z[l]+=int(v)*gp[j]*rp[i]*sp[k]
            return W(z)
        assert not read_y(G)
        Fp,Qp,Pp,Ap,Tp=map(read_y,(F,Q5,P5,A5,T5))
        # F, not the zero reduced G pencil, makes the fifth clock integral.
        assert [f.degree() for f in (Fp,Qp,Pp,Ap,Tp)]==[1,2,2,2,2]
        yy=-Fp[0]/Fp[1]
        assert [f(yy)==0 for f in (Fp,Qp,Pp,Ap,Tp)]==[True,False,True,False,False]
        tail_full(K,W,gg,rr,ss,yy,[read_y(f)[0] for f in H])
        tally[("actual fifth and ninth",m.degree())]+=1
    assert tally==Counter({("exact Gauss guard",6):2,
                           ("actual fifth and ninth",1):2,
                           ("actual fifth and ninth",2):4,
                           ("actual fifth and ninth",4):2,
                           ("actual fifth and ninth",14):1,
                           ("actual fifth and ninth",38):1,
                           ("actual fifth and ninth",74):1})
    print("all full-degree integral r,s,y (degrees 30,2,1), independent ninth 2/4/10 gcds one;",
          "complete fibers",dict(tally),flush=True)
    print("normal arithmetic-front actual-sixth, actual silent eighth excluded",flush=True)

EXPECTED_FINGERPRINT="6f98464b9fd52d531c28306c4bdd2604005daaca37ad926dc25847420ee7ba60"

def cached(path):
    d=json.load(gzip.open(path,'rt'))
    A=d['primitive']
    src=json.dumps(A,separators=(',',':')).encode('ascii')
    assert sha256(src).hexdigest()==d['fingerprint']==EXPECTED_FINGERPRINT
    R=C.from_dict({(i,0,k,0,0):Q(int(a,16),int(b,16))
                   for i,z in enumerate(A) for k,(a,b) in enumerate(z) if int(a,16)})
    assert R.degrees()==(1,0,3721,0,0)
    print("verified reusable guarded head fingerprint",EXPECTED_FINGERPRINT,flush=True)
    return R

if __name__=="__main__":
    if len(argv)>1:
        R=cached(argv[1])
    else:
        _,R,_,d=exact_head()
        assert d==EXPECTED_FINGERPRINT
    N,U=check_locator(R)
    local(R,N,U)
