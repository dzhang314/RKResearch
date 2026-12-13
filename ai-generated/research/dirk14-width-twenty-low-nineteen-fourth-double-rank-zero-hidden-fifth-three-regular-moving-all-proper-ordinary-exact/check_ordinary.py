#!/usr/bin/env python3
"""Single exact guarded L != 0 hull checker; no role or parameter scan."""
from hashlib import sha256
from math import comb
import json
from flint import fmpq as Q, fmpq_poly as APoly

D1_CAP,D2_CAP = 130,204
ZERO,ONE,A = APoly(),APoly([1]),APoly([0,1])
S = (ZERO,ONE)


def need(ok,tag):
    if not ok:
        raise ArithmeticError(tag)


def trim(x):
    p=list(x)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def at(p,i):
    return p[i] if 0<=i<len(p) else 0


def asc(p):
    return [str(p[i]) for i in range(len(p))]


def digest(obj):
    return sha256(json.dumps(obj,separators=(",",":"),sort_keys=True)
                  .encode("ascii")).hexdigest()


def add(f,g):
    return trim(at(f,i)+at(g,i) for i in range(max(len(f),len(g))))


def scale(f,c):
    return trim(x*c for x in f)


def sub(f,g):
    return add(f,scale(g,-1))


def mul(f,g):
    if not f or not g:
        return ()
    v=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            v[i+j]=v[i+j]+x*y
    return trim(v)


def power(f,n,one):
    r=(one,)
    for _ in range(n):
        r=mul(r,f)
    return r


def sc(c):
    return (c,) if c else ()


def bideg(f):
    return max((p.degree() for p in f),default=-1),len(f)-1


def at_a(f,x):
    # Deliberately padded: retain the chosen generic S degree.
    return tuple(p(x) for p in f)


def adiv(f,g,tag):
    need(bool(g),tag+" nonzero divisor")
    q,r=divmod(f,g)
    need(not r and q*g==f,tag+" exact quotient multiply-back")
    return q


def amonic(f):
    return f*(Q(1)/f.leading_coefficient()) if f else ZERO


def axgcd(f,g,tag):
    need(f or g,tag+" nontrivial gcd pair")
    d,v,w=f.xgcd(g)
    s=Q(1)/d.leading_coefficient()
    d,v,w=d*s,v*s,w*s
    need(v*f+w*g==d,tag+" Bezout")
    adiv(f,d,tag+" left")
    adiv(g,d,tag+" right")
    return d,v,w


def squarefree(f,tag):
    need(bool(f),tag+" nonzero input")
    d,_,_=axgcd(f,f.derivative(),tag+" derivative")
    rad=amonic(adiv(f,d,tag+" radical quotient"))
    need(rad.gcd(rad.derivative())==ONE,tag+" squarefree verification")
    return rad


def content(f):
    d=ZERO
    for x in f:
        d=d.gcd(x)
    need(bool(d),"nonzero content")
    return amonic(d)


def legendre(n):
    return APoly([(-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1)])


def data():
    L6,L7=legendre(6),legendre(7)
    H=adiv(L6+L7,A,"shifted H")
    need(H==APoly([14,-336,2520,-8400,13860,-11088,3432]),"literal shifted H")
    num=[L7*(H[i] if i<len(H) else 0)-H*L7[i] for i in range(8)]
    k=[ZERO]*7
    k[6]=num[7]
    for i in range(6,0,-1):
        k[i-1]=num[i]+A*k[i]
    need(all((k[i-1] if i else ZERO)-A*(k[i] if i<7 else ZERO)==num[i]
             for i in range(8)),"kernel quotient multiply-back")
    need(k[6]==H*(-L7[7]) and all(p.degree()<=6 for p in k),"kernel bidegrees")
    k0,k1,k2,k3,k4,k5,k6=k
    q=Q
    al,be,ga=A*q(-6,5),A**2*q(-6,5),A**3*q(-8,7)
    de,ep,ze=A**2*q(3,10),A**3*q(2,5),A**4*q(3,7)

    U3=(k5,k6)
    P2=(k4,k5,k6)
    U1=add(add(scale(P2,al),scale(U3,be)),sc(ga*k6))
    U0=add(add(scale(P2,de),scale(U3,ep)),sc(ze*k6))
    L=(k5-al*k6,2*k6)
    N=add(sub(sc(k3),U1),mul(S,P2))
    E20=sub(sub(U0,mul(S,U1)),sc(k2))
    E21=add(P2,(-de*k6,al*k6))
    E22=sc(-k6)
    E10=sub(scale(mul(S,U0),-1),sc(k1))
    E11=add(U1,(ZERO,de*k6))
    E12=sc(-al*k6)
    E00=sc(-k0)
    E01=U0
    E02=sc(-de*k6)

    # Independent reconstruction of all padded coefficients of D*P - K.
    p=((U0,sc(-de*k6)),(U1,sc(-al*k6)),(P2,sc(-k6)),(U3,),(sc(k6),))
    def pp(i,j):
        return p[i][j] if 0<=i<5 and 0<=j<len(p[i]) else ()
    expected=((E00,E01,E02),(E10,E11,E12),(E20,E21,E22),
              (scale(N,-1),L,()),((),(),()),((),(),()),((),(),()))
    for i in range(7):
        for j in range(3):
            r=add(sub(pp(i-2,j),mul(S,pp(i-1,j))),pp(i,j-1))
            if j==0:
                r=sub(r,sc(k[i]))
            need(r==expected[i][j],"independent padded coefficient")
    need(not sub(E12,scale(E22,al)) and not sub(E02,scale(E22,de)),
         "both B squared cancellations")

    ll,ln,nn=mul(L,L),mul(L,N),mul(N,N)
    def cleared(c0,c1,c2):
        return add(add(mul(ll,c0),mul(ln,c1)),mul(nn,c2))
    F2=cleared(E20,E21,E22)
    F1=cleared(E10,E11,E12)
    F0=cleared(E00,E01,E02)
    P1=add(mul(L,sub(E10,scale(E20,al))),mul(N,sub(E11,scale(E21,al))))
    P0=add(mul(L,sub(E00,scale(E20,de))),mul(N,sub(E01,scale(E21,de))))
    need(mul(L,P1)==sub(F1,scale(F2,al)) and mul(L,P0)==sub(F0,scale(F2,de)),
         "cleared combinations exact")
    need(len(P1)==len(P0)==5 and P1[-1]==A*A*k6*k6*q(-3,50)
         and P0[-1]==A**3*k6*k6*q(1,25),"exact quartic leaders")
    C=add(scale(P0,3),scale(P1,2*A))
    need(len(C)==4 and len(F2)==7 and F2[-1]==k6**3,"cubic and sextic leaders")
    for f,(da,ds) in ((P1,(18,4)),(C,(19,3)),(F2,(24,6))):
        r,t=bideg(f)
        need(r<=da and t==ds,"small resultant bidegrees")

    SG=mul(mul(L,N),mul(sub(mul(mul(S,S),L),scale(N,4)),
                         add(mul((A*A,-A),L),N)))
    need(len(SG)<=11,"S guard degree")
    return H,L7,k6,P1,C,F2,SG


def modq(x):
    return int(x.numerator)*pow(int(x.denominator),-1,17)%17


def mprem(f,g):
    r=list(f)
    while len(r)>=len(g):
        d=len(r)-len(g)
        t=r[-1]*pow(g[-1],-1,17)%17
        for i,y in enumerate(g):
            r[d+i]=(r[d+i]-t*y)%17
        while r and not r[-1]:
            r.pop()
    return tuple(r)


def mmonic(p):
    return tuple(x*pow(p[-1],-1,17)%17 for x in p)


def meval(p,z):
    r=0
    for x in reversed(p):
        r=(r*z+x)%17
    return r


def preflight(k6,P1,C,F2):
    k=k6(1)
    need(k!=0 and modq(k)!=0,"unit normalization in fixed preflight")
    normalized=tuple(tuple(modq(x/k**m) for x in at_a(f,1))
                     for f,m in ((P1,2),(C,2),(F2,3)))
    need(normalized==((16,5,12,11,3),(13,5,11,8),(15,13,11,3,6,15,1)),
         "literal a=1 mod17 input")
    f,g,h=normalized
    u,v=mmonic(f),mmonic(g)
    r=mmonic(mprem(u,v))
    need(r==(6,10,1) and mprem(v,r)==(13,15) and meval(r,-2)==7,
         "first preflight Euclid")
    rr=mprem(h,u)
    need(rr==(10,4,9,11),"second preflight first remainder")
    w=mmonic(rr)
    r=mmonic(mprem(u,w))
    need(r==(12,8,1) and mprem(w,r)==(16,1) and meval(r,1)==4,
         "second preflight Euclid")
    return normalized


def sylvester(f,g,zero):
    n,m=len(f)-1,len(g)-1
    f,g=list(reversed(f)),list(reversed(g))
    return ([[zero]*i+f+[zero]*(m-1-i) for i in range(m)]
            +[[zero]*i+g+[zero]*(n-1-i) for i in range(n)])


def bareiss(f,g):
    T=sylvester(f,g,ZERO)
    n=len(T)
    need(1<=n<=10,"bounded Sylvester order")
    prev,sign=ONE,1
    for i in range(n-1):
        j=next((r for r in range(i,n) if T[r][i]),None)
        if j is None:
            return ZERO
        if j!=i:
            T[j],T[i]=T[i],T[j]
            sign=-sign
        pivot=T[i][i]
        for r in range(i+1,n):
            for c in range(i+1,n):
                T[r][c]=adiv(pivot*T[r][c]-T[r][i]*T[i][c],prev,"Bareiss")
            T[r][i]=ZERO
        prev=pivot
    return sign*T[-1][-1]


def scalar_det(f,g):
    T=sylvester(f,g,Q(0))
    n=len(T); out=Q(1)
    for i in range(n):
        j=next((r for r in range(i,n) if T[r][i]!=0),None)
        if j is None:
            return Q(0)
        if j!=i:
            T[j],T[i]=T[i],T[j]
            out=-out
        pivot=T[i][i]
        out*=pivot
        for r in range(i+1,n):
            k=T[r][i]/pivot
            for c in range(i+1,n):
                T[r][c]=T[r][c]-k*T[i][c]
            T[r][i]=Q(0)
    return out


def exact_resultant(f,g,cap):
    R=bareiss(f,g)
    need(R and R.degree()<=cap,"nonzero exact resultant cap")
    for x in (0,1,-1,2):
        need(R(x)==scalar_det(at_a(f,x),at_a(g,x)),"held padded specialization")
    return R


class Split(Exception):
    def __init__(self,d):
        self.d=d


def block_ring(U):
    class E:
        def __init__(self,x):
            if isinstance(x,E):
                self.p=x.p
            else:
                self.p=(x if isinstance(x,APoly) else APoly([x])) % U

        def __bool__(self):
            return bool(self.p)

        def __eq__(self,x):
            return self.p==E(x).p

        def __add__(self,x):
            return E(self.p+E(x).p)
        __radd__=__add__

        def __neg__(self):
            return E(-self.p)

        def __sub__(self,x):
            return self+(-E(x))

        def __rsub__(self,x):
            return E(x)+(-self)

        def __mul__(self,x):
            return E(self.p*E(x).p)
        __rmul__=__mul__

        def inv(self):
            need(bool(self),"nonzero block coefficient")
            g,v,_=axgcd(self.p,U,"block coefficient")
            if g!=ONE:
                need(0<g.degree()<U.degree(),"proper exact block split")
                raise Split(g)
            z=E(v)
            need(self*z==1,"block inverse multiply-back")
            return z
    return E


def sdivmod(f,g):
    need(bool(g),"nonzero S divisor")
    if len(f)<len(g):
        return (),f
    inv=g[-1].inv()
    r=list(f); q=[0]*(len(f)-len(g)+1)
    while len(r)>=len(g):
        d=len(r)-len(g)
        v=r[-1]*inv
        q[d]=v
        for j,w in enumerate(g):
            r[d+j]=r[d+j]-v*w
        while r and not r[-1]:
            r.pop()
    return trim(q),tuple(r)


def sexact(f,g,tag):
    q,r=sdivmod(f,g)
    need(not r and mul(q,g)==f,tag+" exact S quotient")
    return q


def sxgcd(f,g,one,tag):
    r,t=f,g
    u,v,x,y=(one,),(),(),(one,)
    while t:
        q,s=sdivmod(r,t)
        need(add(mul(q,t),s)==r,tag+" S division identity")
        r,t,u,x,v,y=t,s,x,sub(u,mul(q,x)),y,sub(v,mul(q,y))
    if r:
        inv=r[-1].inv()
        r,u,v=scale(r,inv),scale(u,inv),scale(v,inv)
        sexact(f,r,tag+" left")
        sexact(g,r,tag+" right")
    need(add(mul(u,f),mul(v,g))==r,tag+" S Bezout")
    return r,u,v


def solve_block(U,inputs,SG):
    E=block_ring(U)
    one=E(1)
    p,q,r=(trim(E(c) for c in f) for f in inputs)
    need(len(p)==5 and len(q)<=4 and len(r)==7,"paid fiber degrees")
    g,p1,q1=sxgcd(p,q,one,"first joint S gcd")
    joint,p2,q2=sxgcd(g,r,one,"three-way joint S gcd")
    need(joint and len(joint)<=5,"joint S degree cap")

    def enc(f):
        return [asc(E(c).p) for c in f]
    info=dict(block=asc(U),degree=U.degree(),raw_joint_S_gcd=enc(joint),
              joint_Bezout_hash=digest([enc(p1),enc(q1),enc(p2),enc(q2)]))
    if joint==(one,):
        return dict(info,status="EXCLUDED_UNIT_JOINT_GCD")

    guard=trim(E(x) for x in SG)
    d=len(joint)-1
    raised=power(guard,d,one)
    need(len(raised)<=41,"exact S guard power cap")
    bad,b1,b2=sxgcd(joint,raised,one,"joint exact S guards")
    remain=sexact(joint,bad,"exact split of S guard roots")
    more=dict(guarded_S_gcd=enc(bad),open_S_factor=enc(remain),
              guard_Bezout_hash=digest([enc(b1),enc(b2)]))
    if remain==(one,):
        return dict(info,**more,status="EXCLUDED_EXACT_S_GUARDS")
    return dict(info,**more,status="OPEN")


def fibers(U,inputs,SG):
    degree=U.degree()
    queue=[] if degree==0 else [U]
    out,split=[],[]
    visits=0
    while queue:
        block=queue.pop()
        visits+=1
        need(visits<=2*degree-1,"squarefree block split cap")
        try:
            out.append(solve_block(block,inputs,SG))
        except Split as s:
            other=adiv(block,s.d,"exact coefficient block split")
            need(s.d.degree()>0 and other.degree()>0 and
                 s.d.gcd(other)==ONE,"nonempty coprime blocks")
            split.append(dict(old=asc(block),left=asc(s.d),right=asc(other)))
            queue.extend((s.d,other))
    need(sum(row["degree"] for row in out)==degree,"complete block degree")
    return out,split


def main():
    H,L7,k6,P1,C,F2,SG=data()
    witness=preflight(k6,P1,C,F2)
    c1,cc,c2=(content(f) for f in (P1,C,F2))
    shared=amonic(c1.gcd(cc).gcd(c2))
    adiv(A*H,squarefree(c1,"A1 content"),"A1 all content guarded")
    adiv(H,squarefree(c2,"F2 content"),"F2 all content guarded")
    adiv(A*H,squarefree(shared,"shared content"),"shared content guarded")
    P1=trim(adiv(x,c1,"strip A1 content") for x in P1)
    C=trim(adiv(x,shared,"strip shared C content") for x in C)
    F2=trim(adiv(x,c2,"strip F2 content") for x in F2)
    need(content(P1)==ONE and content(F2)==ONE,"primitive pair anchors")
    r1=exact_resultant(P1,C,D1_CAP)
    r2=exact_resultant(P1,F2,D2_CAP)
    d,v,w=axgcd(r1,r2,"common a resultant gcd")
    rad=squarefree(d,"common a support")
    bad,s,t=axgcd(rad,A*H*L7,"exact vertical guards")
    U=adiv(rad,bad,"retain all unguarded a factors")
    need(U.degree()<=D1_CAP and U.gcd(A*H*L7)==ONE,"unguarded a support")
    rows,split=fibers(U,(P1,C,F2),SG)
    n=sum(row["status"]=="OPEN" for row in rows)
    print(json.dumps(dict(
        scope="moving all-proper ordinary L nonzero scalar hull only",
        preflight_a1_p17=witness, content_A1=asc(c1),content_F2=asc(c2),
        shared_guard_content=asc(shared),resultant_degrees=(r1.degree(),r2.degree()),
        resultant_sha256=(digest(asc(r1)),digest(asc(r2))),
        raw_common_a_gcd=asc(d),common_a_Bezout_hash=digest([asc(v),asc(w)]),
        removed_exact_a_guard=asc(bad),a_guard_Bezout_hash=digest([asc(s),asc(t)]),
        remaining_squarefree_a_block=asc(U),coefficient_splits=split,
        fiber_blocks=rows,open_blocks=n,ordinary_scalar_hull_excluded=not n),
        sort_keys=True,separators=(",",":")))


if __name__=="__main__":
    main()
