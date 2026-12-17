"""Paid three-moment pencil, with distinct/forward and reverse-equal tests."""
import sympy as S
from sympy.polys.rings import ring
from sympy.polys.agca.extensions import FiniteExtension
from itertools import combinations, permutations
from math import prod
import sys

X,k=S.symbols('X k')
D=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1

def tail(p,z,K0,tr,ll,gg,pair_terms=None):
    inv=lambda t:pow(int(t)%p,-1,p)
    h=inv(2)
    Z,av=ring('a',K0); c=lambda a:Z(K0.convert(int(a)%p))
    sg=c(1-z); g0=Z(K0.one-K0.convert(z)*ll)
    def add(U,V):
     q=[(U[i] if i<len(U) else Z.zero)+(V[i] if i<len(V) else Z.zero) for i in range(max(len(U),len(V)))]
     while q and not q[-1]:q.pop()
     return q
    def scale(k,U):return add([],[k*x for x in U])
    def mul(U,V):
     if not U or not V:return []
     q=[Z.zero]*(len(U)+len(V)-1)
     for i,u0 in enumerate(U):
      for j,v0 in enumerate(V):q[i+j]+=u0*v0
     return add([],q)
    def val(U,V):
     q=[]
     for u0 in U[::-1]:q=add(mul(q,V),[u0])
     return q
    def ev(U,v):return val(U,[v])[0]
    def det(C):
     d=len(C); ans=Z.zero
     for w in permutations(range(d)):
      t0=c((-1)**sum(w[i]>w[j] for i in range(d) for j in range(i+1,d)))
      for j,i in enumerate(w):t0*=C[i][j]
      ans+=t0
     return ans
    def div(a,b):
     r=a;q=Z.zero
     while r and r.degree()>=b.degree():
      u=Z(r.LC/b.LC)*av**(r.degree()-b.degree());q+=u;r-=u*b
     return q,r
    def gcd(a,b):
     while b:a,b=b,div(a,b)[1]
     return a*Z(a.LC.inverse()) if a else a
    # Both known raw ninth/tenth clocks form monic K2.
    K2=[Z(x/gg[2]) for x in gg]
    qb=[c(1),c(-5),c(5)]
    wa=[Z.zero,Z.zero,c(h),c(-1-h),Z.one]
    P4=add(wa,scale(Z(ev(K2,Z.one).LC.inverse())*inv(10),mul(qb,K2)))
    assert len(P4)==5
    # Actual monic live hull from three paid weighted moments and the linear E8 row.
    Xearly=mul(mul([Z.zero,Z.one],[-Z.one,Z.one]),[Z(-ll),Z.one])
    G6=mul(mul(qb,[-Z.one,Z.one]),mul(K2,[Z(-tr),Z.one]))
    invP=Z(P4[-1].LC.inverse())
    def remP(v):
        q=v[:]
        while len(q)>=5:q=add(q,scale(-q[-1]*invP,[Z.zero]*(len(q)-5)+P4))
        return [q[i] if i<len(q) else Z.zero for i in range(4)]
    cols=[remP(v) for v in (G6,[Z.zero]+G6,[Z.zero,Z.zero]+G6)]
    def evol(v):
        S8=mul(Xearly,val(v,[Z.one,c(-z)]))
        return det([remP(S8)]+cols)
    wt=mul(mul(mul([Z.zero,Z.one],[Z.one,-Z.one]),[-sg,Z.one]),[-g0,Z.one])
    I=[sum((v*inv(i+j+1) for i,v in enumerate(wt)),Z.zero) for j in range(8)]
    Erow=[evol([Z.zero]*i+[Z.one]) for i in range(6)]
    MM=[[I[i+j] for j in range(4)] for i in range(3)]+[Erow[:4]]
    co=det(MM)
    if not co:return 'singular combined'
    def monic45(n):
        V=[-I[i+n] for i in range(3)]+[-Erow[n]]
        cs=[Z(det([[V[i] if j==k else MM[i][j] for j in range(4)] for i in range(4)]).LC/co.LC) for k in range(4)]
        return cs+[Z.one] if n==4 else cs+[Z.zero,Z.one]
    q4=monic45(4);q5=monic45(5)
    q4a=ev(q4,av);q5a=ev(q5,av)
    if gcd(q4a,q5a).degree()>0:return 'pencil zero gcd'
    bh=add(scale(q4a,q5),scale(-q5a,q4))
    Ds=[c(132)]
    for a0 in (-330,300,-120,20):Ds.append(c(a0)+sg*Ds[-1])
    Ds.reverse(); assert -1+sg*Ds[0]==0
    x0=Z(K0.one-K0.convert(z)*tr)
    Dsa=ev(Ds,av); Rel=Dsa+av*Dsa.diff(av)
    Bprime=q4a*q5a.diff(av)-q5a*q4a.diff(av)
    N0=-30*bh[0]*Rel
    Na=-30*av*Ds[0]*Bprime
    def invmod(a,b):
        r0=b;r1=div(a,b)[1];t0=Z.zero;t1=Z.one
        while r1:
            v,r=div(r0,r1);t0,t1=t1,t0-v*t1;r0,r1=r1,r
        return div(Z(r0.LC.inverse())*t0,b)[1] if r0.degree()==0 else None
    quart=[bh[-1]]
    for w in bh[-2:0:-1]:quart.append(w+av*quart[-1])
    quart.reverse();assert bh[0]+av*quart[0]==0
    if pair_terms is not None:
        assert max(w.degree() for w in quart)==4
        AA=(av*av*N0).exquo(av*av); BB=(-av*N0).exquo(av*av); CC=(N0+Na).exquo(av*av)
        pk=[AA,BB,CC,-quart[3],quart[2],-quart[1],quart[0]]
        R=Z.zero
        for exp,c0 in pair_terms:
            R+=c(int(c0))*q4a**(3-sum(exp[3:]))*prod(z0**i for z0,i in zip(pk,exp))
        assert R.degree()==66
        inlet=R*Z(R.LC.inverse())
        assert inlet.degree()==66 and gcd(inlet,q4a).degree()==0
        assert gcd(inlet,Rel).degree()==0
        def red(f):return f.rem(inlet)
        def arm(k,f):return [red(k*u) for u in f]
        # Actual normalized preterminal living and full raw hulls.
        Sfull=mul(Xearly,val(bh,[Z.one,c(-z)]))
        Gal=mul(G6,[(av-1)*inv(z),Z.one])
        cs,cg,cx=[[red(v) for v in remP(q)] for q in (Sfull,Gal,[Z.zero]+Gal)]
        # bY-cardinal numerator, in normalized forward clocks.
        jfcoef=[sum((red(Sfull[n])*inv(z**(n-1-j)*(n-j)*(n-j+1))
                     for n in range(j+1,len(Sfull))),Z.zero)
                for j in range(len(Sfull)-1)]
        # Monic complementary living quartet in normalized forward clocks.
        qi=invmod(q4a,inlet); assert qi is not None
        Qt=val(quart,[Z.one,c(-z)])
        Qt=arm(qi*c(inv(z**4)),Qt)
        assert Qt[-1]==Z.one
        def remt(f):
            rr=[red(v) for v in f]
            while rr and not rr[-1]:rr.pop()
            while len(rr)>=5:
                rr=[red(v) for v in add(rr,scale(-rr[-1],[Z.zero]*(len(rr)-5)+Qt))]
                while rr and not rr[-1]:rr.pop()
            return rr+[Z.zero]*(4-len(rr))
        # Rank-one remainder test; no division by a Cramer minor or unknown scale.
        Vcal=[red(Na+(av-1)*N0),red(-z*(Na-N0))]
        AL=remt(mul(jfcoef,mul(P4,mul([Z.one,c(-z)],[Z.one-av,c(-z)]))))
        res=inlet
        for i,j in combinations(range(4),2):
            r0=red(cs[i]*cx[j]-cs[j]*cx[i]);r1=red(cg[i]*cs[j]-cg[j]*cs[i])
            BR=remt(mul(Vcal,[r0,r1]))
            for k,m in combinations(range(4),2):
                res=gcd(res,red(AL[k]*BR[m]-AL[m]*BR[k]))
        return inlet.degree(),res.degree(),str(res) if res.degree() else ''
    brack=Dsa*x0*x0*(6*x0*x0-15*av*x0+10*av*av)*inv(120)-av**4*inv(120)*ev(Ds,x0)
    Hx=av**5*Ds[0]*Rel*ev(bh,x0)-4*(x0*Na+(av-x0)*N0)*brack
    pole=Hx.exquo(av).exquo(x0-av)
    assert pole.degree()==14
    qi=invmod(q4a,pole)
    if qi is None:return ('quartic leading',gcd(pole,q4a).degree())
    red=lambda a:div(a,pole)[1]
    quart=[red(qi*u) for u in quart]
    assert quart[-1]==Z.one
    Cmat=[[Z.zero for j in range(4)] for i in range(4)]
    for j in range(3):Cmat[j+1][j]=Z.one
    for i in range(4):Cmat[i][3]=-quart[i]
    A0=red(N0*av*av);B1=-red(N0*av);C2=red(N0+Na)
    pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
    M=[]
    for rh,rk in pairs:
        row=[]
        for i,j in pairs:
            der=(Cmat[rh][i] if rk==j else Z.zero)-(Cmat[rk][i] if rh==j else Z.zero)
            der+=(Cmat[rk][j] if rh==i else Z.zero)-(Cmat[rh][j] if rk==i else Z.zero)
            act=Cmat[rh][i]*Cmat[rk][j]-Cmat[rh][j]*Cmat[rk][i]
            row.append(red(B1*der+C2*act+(A0 if (rh,rk)==(i,j) else Z.zero)))
        M.append(row)
    powers=M; traces=[]
    for i in range(6):
        traces.append(red(sum((powers[i][i] for i in range(6)),Z.zero)))
        if i<5:powers=[[red(sum((powers[h][q]*M[q][j] for q in range(6)),Z.zero)) for j in range(6)] for h in range(6)]
    cfs=[Z.one]
    for j in range(1,7): cfs.append(red(-inv(j)*sum((traces[i-1]*cfs[j-i] for i in range(1,j+1)),Z.zero)))
    gd=gcd(pole,cfs[-1])
    return (pole.degree(),gd.degree(),str(gd) if gd.degree() else '')

def quartic_pair_terms():
    aa,bb,cc=S.symbols('A B C'); r0=S.symbols('r0:4')
    ff,gg,subs=S.symmetrize(S.prod(aa+bb*(i+j)+cc*i*j for i,j in combinations(r0,2)),*r0,formal=True)
    assert gg==0
    terms=S.Poly(ff,aa,bb,cc,*[i for i,j in subs]).terms()
    assert len(terms)==71 and max(sum(i[3:]) for i,c in terms)==3
    return terms


def replay(p,mode):
    K=S.GF(p).frac_field(k); T,x=ring('X',K); kk=K.gens[0]
    inv=lambda t:pow(int(t)%p,-1,p)
    h=inv(2)
    Q=5*x*x-5*x+1; B=x*x*(x-1)**2; W0=x*x*(x-1)*(x-h)
    J=lambda f:T.from_dict({(i+1,):c*inv(i+1) for (i,),c in f.items()})
    p1=B*(x-h); p2=x*p1
    def homogeneous(f,n,d):
        return sum((c*n**i*d**(4-i) for (i,),c in f.items()),K.zero)
    roots=[z for z in range(p) if D(z)%p==0]
    assert 132%p and len(roots)==5
    pair_terms=quartic_pair_terms() if mode=='reverse' else None
    if mode=='reverse':
        assert p==113
        roots=[7,57]  # one place for the irreducible quartic, one for the midpoint
        assert roots[1]==h and all(D(z)%p==0 for z in roots)
    out=[]
    for z in roots:
        F=z*x*D(z*x); fr=F.rem(Q); fb=fr(h); b=fr.get((1,),K.zero)
        L=T(-25*kk*b)+T(-2*inv(3)-500*kk*fb)*(x-h)
        H=J(p1)-T(kk)*F
        G=(H-W0*(x-1)*L).exquo(x*(x-1)*Q)
        jf=J(F)(1)
        assert jf and jf.numer.degree()==jf.denom.degree()==0
        n=(J(p2)-T(J(p2)(1)/jf)*J(F)).exquo(B)
        if mode!='reverse':
            W=(6*n+24*T(n(h))*x*(x-1)).exquo(x-h)
            f=W.get((0,),K.zero)/(W.get((2,),K.zero)+W.get((1,),K.zero))
            assert f and f+1
        line=10*T(G(1))*x-L
        A=line.get((1,),K.zero); B0=line.get((0,),K.zero)
        if mode=='distinct':
            l_n=f*(A+B0); l_d=f*A-B0
            proj=homogeneous(H.exquo(x*(x-1)),l_n,l_d)
            proj=S.Poly(proj.numer.as_expr(),k,modulus=p)
            assert proj.degree()==5
        else:
            CC=6*n-x*x*(x-1)
            assert CC.degree()==3
            assert all(v.numer.degree()==v.denom.degree()==0 for v in CC.values())
            proj=S.Poly(sum(int(v.numer.LC)*inv(v.denom.LC)*X**i for (i,),v in CC.items()),X,modulus=p)
            assert proj.degree()==3
        roles=[]
        for fac,m in proj.factor_list()[1]:
            assert m==1 and fac.is_irreducible
            K0=FiniteExtension(fac.monic()); assert K0.is_Field
            root=K0.generator
            if mode=='distinct':
                u=root
            else:
                tr=ll=root
                def eva(q):
                    return sum((K0.convert(int(v.numer.LC)*inv(v.denom.LC)%p)*tr**i
                                for (i,),v in q.items()),K0.zero)
                if mode=='forward':
                    assert eva(F)
                    u=eva(J(p1))/eva(F)
                else:
                    assert all(v.numer.degree()<=1 and v.denom.degree()==0 for v in (A,B0))
                    coeff=lambda R,j:K0.convert(int(R.numer.get((j,),0))*inv(R.denom.LC)%p)
                    den=coeff(A,1)*tr+coeff(B0,1)
                    assert den
                    u=-(coeff(A,0)*tr+coeff(B0,0))/den
            def fx(g):
                q=S.Poly(g,k,modulus=p)
                return sum((K0.convert(int(c)%p)*u**i for (i,),c in q.terms()),K0.zero)
            def rat(g):
                return fx(g.numer.as_expr())/fx(g.denom.as_expr())
            if mode=='distinct':
                assert rat(A) and rat(l_d)
                tr=-rat(B0)/rat(A); ll=rat(l_n)/rat(l_d)
                assert tr!=ll
            assert tr and tr-1 and ll and ll-1
            gg=[rat(G.get((i,),K.zero)) for i in range(3)]
            assert gg[2] and sum(gg,K0.zero)
            roles.append((fac.degree(),)+tail(p,z,K0,tr,ll,gg,pair_terms))
        out.append((z,sorted(roles)))
    return out

def main():
    argv=sys.argv[1:]
    if argv==['--reverse-equal']:
        out=replay(113,'reverse')
        assert out==[(7,[(1,66,0,''),(2,66,0,'')]),(57,[(1,66,0,''),(1,66,0,''),(1,66,0,'')])]
        print("reverse equal after raw9/raw10: p113 degree66 inlet and paid VA minor gcds one",out)
        return
    spec=[
     (181,'distinct',[(52,[1,4]),(81,[1,4]),(91,[1,2,2]),(101,[2,3]),(130,[1,4])]),
     (239,'forward',[(61,[1,2]),(99,[1,2]),(120,[1,2]),(141,[3]),(179,[3])]),
    ]
    for p,mode,want in spec:
        out=replay(p,mode)
        assert out==[(z,[(i,14,0,'') for i in fs]) for z,fs in want]
        print(mode,p,"paid pencil: degree14 pole and inlet gcds one",out)


if __name__=='__main__':
    main()
