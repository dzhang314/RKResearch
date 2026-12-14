
# Reuse BB, cp and the same pair_data after the projective count setup.
def exclude_rational_clock_pairs():
    from fractions import Fraction as Q
    from math import comb, inf, prod
    def rational(t): return Q(int(t.numerator),int(t.denominator))
    def val(t):
        a,b=rational(t).as_integer_ratio()
        if not a: return inf
        q=0
        while a%7==0: a//=7; q+=1
        while b%7==0: b//=7; q-=1
        return q
    def red(t,m=7):
        a,b=rational(t).as_integer_ratio()
        return a*pow(b,-1,m)%m
    def view(P,i,j):
        P=P.clear_denoms(convert=True)[1].primitive()[1]
        return {(P.degree(X)-a if i else a,P.degree(Z)-b if j else b):Q(int(v))
                for (a,b),v in P.terms()}
    def MV(P,u,v,m): return sum(red(c,m)*pow(u,i,m)*pow(v,j,m) for (i,j),c in P.items())%m
    def shift(P,a,b):
        D={}
        for (i,j),v in P.items():
            for k in range(i+1) if a else [i]:
                for l in range(j+1) if b else [j]:
                    D[k,l]=D.get((k,l),0)+v*comb(i,k)*a**(i-k)*comb(j,l)*b**(j-l)
        return {k:v for k,v in D.items() if v}
    def directions(Ps):
        ds=[min(i+j for i,j in P) for P in Ps]
        return [(a,b) for a,b in [(1,b) for b in range(7)]+[(0,1)]
                if all(not MV({k:v for k,v in P.items() if sum(k)==d},a,b,7)
                       for P,d in zip(Ps,ds))]
    def blow(P,t,swap):
        if swap: P={(j,i):v for (i,j),v in P.items()}
        d=min(i+j for i,j in P)
        return shift({(i+j-d,j):v for (i,j),v in P.items()},0,t)
    centers=[(0,Q(5,6),()),(0,Q(2,3),(Q(1,3),False)),(0,Q(3,4),(Q(-1,4),False)),
             (1,0,()),(1,1,(-1,False)),(1,None,(0,True)),(Q(1,2),1,(2,False)),
             (None,Q(2,3),()),(None,None,())]
    charts={(i,j):[view(P,i,j) for P in (BB,cp)] for i in (False,True) for j in (False,True)}
    rz=lambda a: None if a is None else red(a)
    assert {(a,b) for a in [*range(7),None] for b in [*range(7),None]
            if not any(MV(P,a or 0,b or 0,7) for P in charts[a is None,b is None])} == (
            {(rz(a),rz(b)) for a,b,_ in centers}|{(None,4)})
    def lifts(Ps,L,k):
        m=7**k;d=m//7
        return [(a+i*d,b+j*d) for a,b in L for i in range(7) for j in range(7)
                if not any(MV(P,a+i*d,b+j*d,m) for P in Ps)]
    Ps=charts[True,False]
    L=lifts(Ps,[(0,4)],2)
    assert len(L)==7 and not lifts(Ps,L,3)
    for a,b,H in centers:
        Ps=[shift(P,a or 0,b or 0) for P in charts[a is None,b is None]]
        assert all(not P.get((0,0),0) for P in Ps)
        if not H:
            assert not directions(Ps)
            continue
        t,swap=H
        assert directions(Ps)==([(0,1)] if swap else [(1,red(t))])
        Ps=[blow(P,t,swap) for P in Ps]
        if a!=Q(1,2):
            assert all(not P.get((0,0),0) for P in Ps) and not directions(Ps)
        else:
            # x=1/2+7U, z=1+7U(2+7W). Divide scalar p-content only.
            Bs=[]
            for P in Ps:
                e=min(val(v)+i+j for (i,j),v in P.items())
                Bs.append({(i,j):v*Q(7)**(i+j-e) for (i,j),v in P.items()})
            L=[(0,0)]
            for k,expected in enumerate([(4,6),(4,13),(249,258)],1):
                L=lifts(Bs,L,k)
                assert L==[expected]
    # Closed p-adic balls centered at exact rationals, with error valuation >= n.
    class Ball:
        def __init__(self,c=0,n=inf):
            self.c,self.n=(c.c,c.n) if type(c) is Ball else (rational(c),n)
        def v(a): return min(val(a.c),a.n)
        def unit_val(a,k): return val(a.c)==k and a.n>k
        def __neg__(a): return Ball(-a.c,a.n)
        def __add__(a,b):
            b=Ball(b);return Ball(a.c+b.c,min(a.n,b.n))
        __radd__=__add__
        def __sub__(a,b): return a+-Ball(b)
        def __rsub__(a,b): return Ball(b)+-a
        def __mul__(a,b):
            b=Ball(b);return Ball(a.c*b.c,min(a.v()+b.n,b.v()+a.n))
        __rmul__=__mul__
        def __truediv__(a,b):
            b=Ball(b);k=b.v();assert b.unit_val(k)
            return Ball(a.c/b.c,min(a.n-k,a.v()+b.n-2*k))
        def __rtruediv__(a,b): return Ball(b)/a
        def __pow__(a,k): return prod([a]*k,start=Ball(1))
    U,W=Ball(249,3),Ball(258,3)
    x,z=Q(1,2)+7*U,1+7*U*(2+7*W)
    def ev(P): return sum(x**i*z**j*v for (i,j),v in s.Poly(P,X,Z).terms())
    D=ev(Delta); S,V=ev(NS)/D,ev(NV)/D
    assert D.unit_val(2) and S.unit_val(0) and V.unit_val(-2)
    A,B=7*S,49*V
    assert min(A.n,B.n)>=2 and (red(A.c),red(B.c))==(0,6)
    for u in (1,-1):
        roots=[t for t in range(49) if t%7==u%7 and not red(t*t-A.c*t+B.c,49)]
        assert len(roots)==1
        a=Ball(Q(roots[0],7),1); b=S-a
        c=[Ball(),a,b,z,x]
        assert all((c[i]-c[j]).unit_val(-1 if {i,j}&{1,2} else 0)
                   for i in range(5) for j in range(i))
        m,P,_,Wt=pair_data(c,prod)
        d=a*Wt(1,2)/(P*m[2]); wbz=Wt(2,3)/P
        e1=a+b+x+z;e2=a*b+(a+b)*(x+z)+x*z;e3=a*b*(x+z)+x*z*(a+b)
        wxx=(154-156*e1+150*e2-120*e3)/(720*prod(x-y for y in c[:4]))
        T=m[4]*(1-x)-wxx
        assert m[2].unit_val(4) and P.unit_val(3) and d.unit_val(-1) and wbz.v()>=3
        assert (1-z).unit_val(1) and wxx.unit_val(0) and T.unit_val(0) and (wxx-T).v()>0
        # The two terms with a pole at z=1 add to valuation -2, strictly lowest in (4).
        assert ((x-b+(z-b)*wxx/T)/(1-z)).unit_val(-2)
    print("mod 7, one blowup per center and three digits: no rational (x,z) in the chart")

exclude_rational_clock_pairs()
