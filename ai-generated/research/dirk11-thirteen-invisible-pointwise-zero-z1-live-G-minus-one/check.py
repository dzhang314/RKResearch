"""Exact live-G fourth slope-minus-one projection and chronological exclusions."""
import sympy as S
from flint import nmod_poly
from fractions import Fraction
import argparse
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,default=103)
A.add_argument('--factor',type=int)
args=A.parse_args()
if args.factor is None:args.factor={103:2,227:5}[args.prime]

X,P,z=S.symbols('X P z')
K=5*(P+6)*X**3+S.Rational(16,3)*P*(P+6)*X*X+6*P*P*X
Q=(P+6)*X*X+P*(P+6)*X+P*P
cols=[4*(X-1)*Q,-(X-1)*K,-4*X*(X-1)*Q,X*(X-1)*K]
def ev(h,j):
    q=S.Poly(h,X)
    return sum(q.nth(i)*S.Rational(1,(i+j+2)*(i+j+3))*z**(5-i) for i in range(q.degree()+1))
M=S.Matrix([[ev(c,j) for c in cols] for j in range(4)])
D=S.factor(M.det(method='domain-ge'))

factors=S.factor_list(D)[1]
assert [(S.Poly(f,P,z).degree(P),S.Poly(f,P,z).degree(z),n) for f,n in factors]==[(1,0,1),(1,0,2),(0,1,6),(5,8,1)]
assert [v for v,n in factors[:3]]==[P+6,P,z]
U=factors[-1][0]
def other(rows):
    N=M[rows,:]
    v=[(-1)**j*N[:,[k for k in range(4) if k!=j]].det(method='domain-ge') for j in range(4)]
    fac=S.factor_list(v[0]*v[3]-v[1]*v[2])[1]
    assert len(fac)==2 and fac[0]==(z,6)
    assert S.Poly(fac[-1][0],P).degree()==12 and fac[-1][1]==1
    return fac[-1][0]
V,W=other([0,1,2]),other([0,1,3])
r=[S.Poly(S.resultant(U,i,P),z,domain=S.QQ) for i in [V,W]]
for q in r:assert [(f.degree(),n) for f,n in q.factor_list()[1]]==[(1,36),(21,2),(60,1)]
gf=r[0].gcd(r[1]).factor_list()[1]
assert [(f.degree(),n) for f,n in gf]==[(1,36),(60,1)] and gf[0][0].monic()==S.Poly(z,z,domain=S.QQ)
D60=gf[1][0].monic(); assert D60.is_irreducible
parameter_symbol, jacobi_matrix, primary_U, primary_V = P, M, U, V
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
               for j,e in enumerate(M[0]))

def Ext(conf,base):
    n=len(conf)
    class E:
        def __init__(self,v):self.v=v
        @staticmethod
        def c(t):return t if isinstance(t,E) else E([base(t)]+[base(0)]*(n-1))
        @staticmethod
        def gen():
            if n==1:return E.c(-conf[0])
            return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            arr=[base(0)]*(2*n-1)
            for i,a in enumerate(self.v):
                for j,b in enumerate(E.c(t).v):arr[i+j]+=a*b
            for i in range(2*n-2,n-1,-1):
                for j in range(n):arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E.c(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,b):return self.v==E.c(b).v
        def norm(self):
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            return det(M)
        def inv(self):
            if n==1:return E.c(self.v[0].inv())
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]]) for j in range(n)]
            d=sum(a*b for a,b in zip(cof,M[0])).inv()
            u=E([c*d for c in cof]);assert self*u==1
            return u
        def __truediv__(self,b):return self*E.c(b).inv()
        def __rtruediv__(self,b):return E.c(b)*self.inv()
    return E

def run(p,fi):
    assert S.isprime(p) and p>11
    def rr(t):
        t=S.Rational(t)
        return int(t.p)*pow(int(t.q),-1,p)%p
    def nmp(t):
        if not isinstance(t,S.Poly):t=S.Poly(t,z,domain=S.QQ)
        return nmod_poly([rr(t.nth(i)) for i in range(t.degree()+1)] if not t.is_zero else [],p)
    mod=nmp(D60)
    assert mod.degree()==60 and mod[60]==1
    pieces=sorted((q for q,_ in mod.factor()[1]),key=lambda q:(q.degree(),list(map(int,q.coeffs()))))
    mod=pieces[fi]
    assert mod.factor()[1]==[(mod,1)] and mod.degree()=={(103,2):58,(227,5):24}[(p,fi)]
    print('Certified residue place',p,fi,'degree',mod.degree(),flush=True)
    class E:
        def __init__(self,t):
            if isinstance(t,E):self.q=t.q
            elif isinstance(t,nmod_poly):self.q=t%mod
            else:
                t=Fraction(t)
                self.q=nmod_poly([t.numerator*pow(t.denominator,-1,p)%p],p)
        def __add__(self,t):return E(self.q+E(t).q)
        __radd__=__add__
        def __neg__(self):return E(-self.q)
        def __sub__(self,t):return self+-E(t)
        def __rsub__(self,t):return E(t)+-self
        def __mul__(self,t):return E(self.q*E(t).q)
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,t):return self.q==E(t).q
        def inv(self):
            gg,g0,g1=self.q.xgcd(mod)
            assert gg==1, 'nonunit degree '+str(gg.degree())
            v=E(g0)
            assert self*v==1
            return v
        def __truediv__(self,t):return self*E(t).inv()
        def __rtruediv__(self,t):return E(t)*self.inv()
    def pea(t):return E(nmp(t))
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a

    Z=E(nmod_poly([0,1],p)); Z.inv()
    def at(f):
        return E(nmp(f))
    def fast_det(rows):
        n=len(rows); Q=[u[:] for u in rows]; det=E(1)
        for i in range(n):
            pivot=None
            for k in range(i,n):
                try: inv=Q[k][i].inv()
                except AssertionError: continue
                pivot=k; break
            assert pivot is not None, 'no common unit pivot in determinant'
            if pivot!=i:Q[pivot],Q[i]=Q[i],Q[pivot];det=-det
            det*=Q[i][i]
            for j in range(i+1,n):
                a=Q[j][i]*inv
                for k in range(i+1,n):Q[j][k]-=a*Q[i][k]
        return det
    u=S.Poly(primary_U,parameter_symbol,domain=S.QQ[z]); v=S.Poly(primary_V,parameter_symbol,domain=S.QQ[z])
    cols=[[at(u.nth(i)) for i in range(6)],[at(v.nth(i)) for i in range(13)]]
    data=[(j,cols[0]) for j in range(11)]+[(j,cols[1]) for j in range(4)]
    def subm(k):
        js=list(range(15,1,-1))+[k]
        return [[f[c-i] if 0<=c-i<len(f) else E(0) for c in js] for i,f in data]
    p0=-fast_det(subm(0))/fast_det(subm(1))
    p0.inv(); (p0+6).inv()
    print('linear p recovered and live',flush=True)
    assert ev(cols[0],p0,E)==0 and ev(cols[1],p0,E)==0
    def evalp(f):
        f=S.Poly(f,parameter_symbol,domain=S.QQ[z])
        return ev([at(f.nth(i)) for i in range(f.degree()+1)],p0,E)
    rows=[[evalp(jacobi_matrix[i,j]) for j in range(4)] for i in range(3)]
    cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in rows]) for j in range(4)]
    a0=cof[1]/cof[3]; beta=cof[2]/cof[3]
    beta.inv(); a0.inv(); (a0-1).inv()
    assert cof[0]==cof[3]*a0*beta
    print('rank-three Jacobi moment and both a,b physical distinctions live',flush=True)
    u0=p0*p0/(p0+6)
    s2=(16*p0/3-4*beta)/5; s1=(6*u0-4*beta*p0)/5; s0=-4*beta*u0/5
    Sh=[s0,s1,s2,E(1)]
    def poly_ring(Q):
        class Poly:
            def __init__(self,l):self.l=l
            @classmethod
            def _c(cls,a):
                if isinstance(a,cls):return a
                return cls([Q(a)])
            def __add__(self,b):
                a=self.l;b=self._c(b).l
                return Poly([(a[i] if i<len(a) else Q(0))+(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))])
            __radd__=__add__
            def __neg__(self):return Poly([-j for j in self.l])
            def __sub__(self,b):return self+-self._c(b)
            def __rsub__(self,b):return self._c(b)+-self
            def __mul__(self,b):
                b=self._c(b)
                out=[Q(0)]*(len(self.l)+len(b.l)-1)
                for i,x in enumerate(self.l):
                    for j,y in enumerate(b.l):out[i+j]+=x*y
                return Poly(out)
            __rmul__=__mul__
            def __pow__(self,k):
                out=self._c(1)
                for _ in range(k):out*=self
                return out
            def ev(self,t,k):return ev(self.l,t,k)
        return Poly
    def norm(v,depth):
        for _ in range(depth):v=v.norm()
        return v

    def P(t):return t*(t*t+t*p0+u0)
    def IP(t):return t**4/4+t**3*p0/3+t*t*u0/2
    def IIP(t):return t**5/20+t**4*p0/12+t**3*u0/6
    def M(t):return t**6/6+t**5*p0/5+t**4*u0/4
    Old=Ext(Sh[:3],E); t=Old.gen(); k=Old.c
    ps=P(t); ps.inv()
    bB=(IP(t)/ps).v; cC=(IIP(t)/ps).v
    assert bB[2]==0 and bB[1]==-1 and bB[0]==beta
    bB=bB[:2]
    def B(t,k):return ev(bB,t,k)
    def C(t,k):return ev(cC,t,k)
    def So(t,k):return ev(Sh,t,k)
    def R0(t,k):return t*So(t,k)
    def IR0(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def Hc(t,k):
        zt=k(Z)*t
        return t*(42*zt**4-84*zt**3+56*zt*zt-14*zt+1)
    b0=E(1); Ub=IP(b0)/B(b0,E)-P(b0); Ub.inv()
    Gb=Ub+P(b0); Gb.inv()

    K0=(-IR0(t,k)/ps).v
    def K(t,k):return ev(K0,t,k)
    assert K(b0,E)*Gb==-IR0(b0,E)
    assert K(t,k)==B(t,k)**2*4/5
    rb=R0(b0,E); rb.inv()
    # Four actual pure samples pin each cubic modulo the same invisible D.
    A4=(Hc(t,k)/ps).v
    O4=(-J(t,k)/ps).v
    T4=(M(t)/ps).v
    A3=(Hc(b0,E)/Gb-ev(A4,b0,E))/So(b0,E)
    O3=(-J(b0,E)/Gb-ev(O4,b0,E))/So(b0,E)
    T3=(M(b0)/Gb-ev(T4,b0,E))/So(b0,E)
    def Ai(t,k):return ev(A4,t,k)+k(A3)*So(t,k)
    def Oi(t,k):return ev(O4,t,k)+k(O3)*So(t,k)
    def Ti(t,k):return ev(T4,t,k)+k(T3)*So(t,k)
    def pol_eval(co,x,c):
        p=c(co[-1])
        for z0 in reversed(co[:-1]):p=p*x+z0
        return p
    def p_div(vec,root):
        vv=vec[:]
        for i in range(len(vv)-1,0,-1):vv[i-1]+=vv[i]*root
        assert vv[0]==0
        return vv[1:]
    Pre=poly_ring(E); c=Pre._c
    r=Pre([E(0),E(1)])
    Br=pol_eval(bB,r,c); Cr=pol_eval(cC,r,c)
    F0=Cr*c(B(b0,E))-(r-1)*Br**2
    assert len(F0.l)==4 and F0.l[-1]==-1  # exact leading coefficient
    F0.l[-1].inv()
    Ra=Ext([j/F0.l[-1] for j in F0.l[:-1]],E)
    Q=Ra.c; rr=Ra.gen(); aa=Q(a0)
    Br=B(rr,Q); Cr=C(rr,Q)
    Br.inv(); Ai(rr,Q).inv()
    dr=(rr-1)*Br/B(b0,E)
    assert Cr==dr*Br
    ds=Ai(rr,Q)
    ep=(Oi(rr,Q)-K(rr,Q))/ds
    nu=(Ti(rr,Q)-(Br+(rr*rr-1)*dr))/ds

    # Second later ghost before a, with arbitrary and distinct clock.
    PQ=poly_ring(Q); c=PQ._c
    s=PQ([Q(0),Q(1)])
    Cs=pol_eval(cC,s,c); Bs=pol_eval(bB,s,c); Ss=pol_eval(Sh,s,c)
    Os=pol_eval(O4,s,c)+c(O3)*Ss; Ts=pol_eval(T4,s,c)+c(T3)*Ss; As=pol_eval(A4,s,c)+c(A3)*Ss
    Ks=pol_eval(K0,s,c); pp0=Ks*c(Ub/rb)
    H0=Os-c(ep)*As-Ks
    H1=s*s*Bs-Ts+c(nu)*As-(s+rr)*Cs+c(rr-1)*(s-1)*pp0
    assert len(H0.l)==4 and len(H1.l)==4
    f0,f1=map(lambda p:p_div(p.l,rr),[H0,H1])
    f0[-1].inv()
    Sa=Ext([j/f0[-1] for j in f0[:-1]],Q); sz=Sa.gen()
    norm(ev(f1,sz,Sa.c),2).inv()
    print('Two ghosts after b before a: exact quadratics, with the same-number factor removed, are incompatible.')

    # Proper a immediately follows first later ghost r.
    gamma=PQ([Q(0),Q(1)])
    a=aa; G=gamma*B(a,Q)-IP(a); JJ=gamma*C(a,Q)-IIP(a); U=gamma-P(a)
    D=c(Hc(a,Q))-gamma*Ai(a,Q)
    h0=gamma*K(a,Q)+IR0(a,Q)
    h1=gamma*Oi(a,Q)+c(ep)*D+J(a,Q)
    da=(h1-h0)*c(((a-1)*R0(a,Q)).inv())
    pb=(h0-da*R0(a,Q))*c(Ub/rb)
    tr=(JJ-da*G)*c(Br.inv())
    f1=pb+c(rr*rr)*tr+c(a*a)*da*U+M(a)-gamma*Ti(a,Q)-c(nu)*D
    assert len(f1.l)==3
    eta=(rr-1)*dr*dr/ds
    jcross=c(1-a)*da*da*U+c(rr-1)*(c(a-rr-dr)-da)*tr-c(eta)*D
    assert len(jcross.l)==4
    f1.l[-1].inv()
    G5=Ext([q/f1.l[-1] for q in f1.l[:-1]],Q)
    norm(jcross.ev(G5.gen(),G5.c),2).inv()
    print('One ghost after the fourth, then fifth: the genuine quadratic and commutator cubic are incompatible.')

    # If a precedes first ghost, its actual adjacent state.
    Pre=poly_ring(E); c=Pre._c
    g=Pre([E(0),E(1)])
    a=a0; G=g*B(a,E)-IP(a); JJ=g*C(a,E)-IIP(a); U=g-P(a)
    F=JJ*(G+c(a-1)*U)-c(a-1)*G**2
    assert len(F.l)==3
    F.l[-1].inv()
    Af=Ext([q/F.l[-1] for q in F.l[:-1]],E); Q=Af.c; ga=Af.gen()
    a=Q(a0); g=G.ev(ga,Q); j=JJ.ev(ga,Q); u=U.ev(ga,Q); d=j/g
    DA=Hc(a,Q)-Ai(a,Q)*ga
    g.inv(); DA.inv()
    pp=(g-d*u)/Ub
    ep=(pp*Q(rb)+d*a*R0(a,Q)-J(a,Q)-Oi(a,Q)*ga)/DA
    nu=(g+(a*a-1)*d*u+M(a)-Ti(a,Q)*ga)/DA
    PK=poly_ring(Q); c=PK._c
    r=PK([Q(0),Q(1)])
    Cs=pol_eval(cC,r,c); Bs=pol_eval(bB,r,c); Ss=pol_eval(Sh,r,c)
    Os=pol_eval(O4,r,c)+c(O3)*Ss; Ts=pol_eval(T4,r,c)+c(T3)*Ss; As=pol_eval(A4,r,c)+c(A3)*Ss
    Ks=pol_eval(K0,r,c)
    ta=(Os-c(ep)*As-Ks)*c(((a-1)*R0(a,Q)).inv())
    pb=(Ks-ta*R0(a,Q))*c(Ub/rb)
    td=Bs-pb-ta*u
    f0=Cs-(r-1)*pb-(r-c(a))*ta*u
    f1=pb+c(a*a)*ta*u+r*r*td-Ts+c(nu)*As
    assert len(f0.l)==5 and len(f1.l)==6
    f0.l[-1].inv()
    Rb=Ext([q/f0.l[-1] for q in f0.l[:-1]],Q)
    norm(f1.ev(Rb.gen(),Rb.c),2).inv()
    print('Fifth immediately after b, then arbitrary ghost: the degree-four and degree-five rows are incompatible.')

if __name__=='__main__':
    print(f'Exact rank-safe degree-60 slope-minus-one clock at {args.prime}.')
    run(args.prime,args.factor)
