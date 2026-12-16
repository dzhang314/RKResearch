#!/usr/bin/env python3
"""Exact split-place guards for the partially shared, one-external-clock DIRK14 mask.

Uses the unchanged Laurent quotient and actual cyclic row solver from the
adjacent six-shared chart. All products refer to nonzero residues, not
approximations of the real roots.
"""
from pathlib import Path
from runpy import run_path
from itertools import combinations, permutations
from math import prod, isqrt

def helpers(p,roots):
    assert all(p%d for d in range(2,isqrt(p)+1))
    D6=[1,-27,225,-825,1485,-1287,429]
    def ip(x):return pow(x%p,-1,p)
    def hull(R):
     a=[1]
     for r in R:
      w=[0]*(len(a)+1)
      for j,t in enumerate(a):w[j]=(w[j]-t*r)%p;w[j+1]=(w[j+1]+t)%p
      a=w
     return a
    def ev(f,x):
     v=0
     for w in reversed(f):v=(v*x+w)%p
     return v
    assert len(set(roots+[0,1]))==8 and D6[-1]%p and all(ev(D6,r)==0 for r in roots)
    def card(T,x):
     A=[y for y in T if y!=x]
     return [(v*ip(prod(x-y for y in A)))%p for v in hull(A)]
    def intat(f,x):return x*ev([a*ip(j+1)%p for j,a in enumerate(f)],x)%p
    def det(A):
     A=[list(map(lambda x:x%p,row)) for row in A];d=1
     for j in range(len(A)):
      q=next((i for i in range(j,len(A)) if A[i][j]),None)
      if q is None:return 0
      if q!=j:A[q],A[j]=A[j],A[q];d=-d
      v=A[j][j];d=d*v%p
      for i in range(j+1,len(A)):
       r=A[i][j]*ip(v)%p
       A[i]=[(w-r*x)%p for x,w in zip(A[j],A[i])]
     return d%p
    def trace(a,t):
     m=[intat([0]*j+hull((0,a,t)),a) for j in range(4)]
     G=[m[1]*m[3]-m[2]**2,m[1]*m[2]-m[0]*m[3],m[0]*m[2]-m[1]**2]
     return lambda x:x*(x-a)*ev(G,x)%p
    def ph(x,y):return 2*(4*x*x-5*x*y-5*y*y)*ip(5*(x-2*y))%p
    return ip,hull,ev,card,intat,det,trace,ph


def check_seven(p,R):
    inv,hull,ev,card,intat,_,_,_=helpers(p,R)
    def J(f):return [0]+[x*inv(j+1)%p for j,x in enumerate(f)]
    stats=[1,1,1,1];bad=[]
    for a,b in permutations(R,2):
     B=[x for x in R if x not in (a,b)];Q=hull([0,*B]);den=ev(J(Q),a)
     if not den:
      bad.append(("lambda_den",a,b));continue
     s=ev(J([0]+Q),a)*inv(den)%p
     vs=prod(s-x for x in [0,a,*B])%p
     if not vs:
      bad.append(("lambda_coll",a,b,s));continue
     D=[s,*B];U=[0,*D]
     W={x:ev(J(card(U,x)),a) for x in D}
     wg=prod(W.values())%p
     if not wg:
      bad.append(("zero_w",a,b,s,W));continue
     K=sum(inv(W[x]*prod(x-y for y in D if y!=x)**2) for x in D)%p
     stats=[x*y%p for x,y in zip(stats,[den,vs,wg,K])]
     if not K:bad.append(("square",a,b,s))
    assert not bad,(p,bad)
    assert stats=={1237:[708,680,749,160],100279:[19095,22751,40055,7403]}[p]
    print('external first receiver square:',p,30,stats)


def check_zero_diagonal_eight(p,R):
    inv,hull,ev,card,intat,_,_,_=helpers(p,R)
    def J(f):return [0]+[x*inv(j+1)%p for j,x in enumerate(f)]
    stats=[1,1,1];bad=[];counts=0
    for a,b in permutations(R,2):
     B=[x for x in R if x not in (a,b)];Q=hull([0,*B]);den=ev(J(Q),a)
     if not den:
      bad.append(("lambda_den",a,b));continue
     s=ev(J([0]+Q),a)*inv(den)%p
     if any(s==x for x in (0,a,*B)):
      bad.append(("coll",a,b,s));continue
     D=[s,*B]
     S=lambda x: x*(35*x**3-60*a*x*x+30*a*a*x-4*a**3)%p
     for u,v in permutations(D,2):
      for w in D:
       if w==v:continue
       counts+=1
       if not S(v):bad.append(("pstar",a,b,s,u,v,w));continue
       Z_v=-v**3*inv(6*u*(u-v))%p
       Z_w=Z_v*S(w)*inv(S(v))%p
       a4=u*(u-v)*(2*u-v)*inv(2)%p
       M1=(w*w*inv(2)-u*Z_w)%p
       M2=(w**3*inv(3)-u*u*Z_w)%p
       b_v=(w*M1-M2)*inv(v*(w-v))%p
       b_w=(M2-v*M1)*inv(w*(w-v))%p
       val=(u**3*Z_w+v**3*b_v+w**3*b_w-w**4*inv(4)-a4*Z_w)%p
       stats=[x*y%p for x,y in zip(stats,(S(v),w-v,val))]
       if not val:bad.append(("w",a,b,s,u,v,w))
    assert not bad and counts==2400,(p,counts,bad)
    assert stats=={1237:[927,704,661],100279:[67189,10099,84877]}[p]
    print('external zero-diagonal physical eight:',p,counts,stats)


def check_cyclic_eight():
    shared=run_path(str(Path(__file__).with_name("dirk14-six-shared-zero-clock-replay.py")))
    p,roots,ip,hull,intat,card,E,bases,test=(
        shared[k] for k in ("p","roots","ip","hull","intat","card","E","bases","test")
    )
    assert p==100279 and roots==[26138,39768,49844,50436,60512,74142]
    from collections import defaultdict
    g=pow(5,(p+1)//4,p)
    assert g*g%p==5
    Piv=defaultdict(set);counts=defaultdict(int);prods=defaultdict(lambda:[1,1,1]);bad=[]
    guards=[1,1,1];gc=[0,0,0];fail=[]
    for a,b in permutations(roots,2):
     B=[x for x in roots if x not in (a,b)]
     for sig in (-1,1):
      lam=a*(5+sig*g)*ip(10)%p
      D=[lam,*B];T=[0,a,*D]
      assert len(set(T))==7
      o={x:intat(card(T,x),a) for x in T}
      if not all(o[x] for x in [a,*D]):fail.append(("omega",a,b,lam,o))
      for kk in (0,1,2):
       for L in combinations(B,kk):
        val=intat(hull([0,lam,*L]),lam)
        gc[kk]+=1;guards[kk]=guards[kk]*val%p
        if not val:fail.append(("clean",a,b,lam,L))
      dd={x:E(ip(o[x]*prod(x-y for y in D if y!=x))) for x in D}
      for u,v,w,x in permutations(D,4):
       fs,=bases(dd,lam,u,v,w,x)
       typ=0 if lam==u else 1 if lam==v else 2 if lam==w else 3
       Piv[typ].add(fs[0].ext())
       counts[typ]+=1
       try:
        bounds=((0,2),(-1,1),(0,2),(0,0))[typ]
        vals=test(fs,*bounds)
        prods[typ]=[z*y%p for z,y in zip(prods[typ],vals)]
       except AssertionError:
        bad.append((a,b,lam,u,v,w,x,typ,[z.a for z in fs]))

    assert not fail and not bad,(fail,bad)
    assert gc==[60,240,360] and guards==[58389,32406,17910]
    assert [counts[i] for i in range(4)]==[1440,1440,1440,2880]
    assert [prods[i] for i in range(4)]==[[19696,81755,68719],[40778,8294,10761],
                                        [42520,33466,10761],[30668,1,1]]
    print("external λ-hulls:",gc,guards)
    print("external nonzero-diagonal cyclic rows:",[counts[i] for i in range(4)],
          [prods[i] for i in range(4)])


def check_unit_nine(p,roots,roles=None):
    ip,hull,ev,card,intat,det,trace,ph=helpers(p,roots)
    bad={}; stats={}; counts={}
    def add(k,val,*args):
     val%=p
     stats[k]=stats.get(k,1)*val%p
     counts[k]=counts.get(k,0)+1
     if not val:bad.setdefault(k,[]).append(args)
    if roles is None:
     roles0=((a,b,[1]+[x for x in roots if x not in (a,b)]) for a,b in permutations(roots,2))
    else:
     roles0=roles
    for a,b,S in roles0:
     for x in [a]+S:
      add("card",intat(card([0,a,*S],x),a),a,b,x)
     for U in combinations(S,3):
      f=hull([0,*U])
      M=[[x*(x-a)*(5*x*x-5*a*x+a*a),
          x*(x-a)*(14*x**3-21*a*x*x+9*a*a*x-a**3),intat(f,x)] for x in U]
      add("aligned3",det(M),a,b,U)
     for t in S:
      V=trace(a,t)
      for x in S:
       if x!=t:add("V",V(x),a,b,t,x)
      for x,y in combinations([k for k in S if k!=t],2):
       add("comparator",y**3*(2*x-y)*V(x)+x**3*(x-2*y)*V(y),a,b,t,x,y)
     for u,v,w in permutations(S,3):
      V=trace(a,u)
      hu,hv=ph(u,v),ph(v,u)
      hw=(hu+(w-u)*(hv-hu)*ip(v-u))%p
      e_v=v**3*(v-2*u)*ip(12)%p
      F=hull([0,u,v,w])
      res=((hw-u-v-w)*e_v*V(w)+intat(F,w)*V(v))%p
      add("triple",res,a,b,u,v,w)
      e_w=-e_v*w**3*(2*v-w)*ip(v**3*(v-2*w))%p
      fw=(u+v+w-intat(F,w)*ip(e_w))%p
      def phi(x):return (hv+(x-v)*(fw-hv)*ip(w-v))%p
      rho=2*ip(u*(v-u)*(v-2*u))%p
      for t,s,es in ((v,w,e_w),(w,v,e_v)):
       V=trace(a,t);Vs=V(s)
       add("pairA",(phi(u)-u-v-w)*es*V(u)+intat(F,u)*Vs,a,b,u,v,w,t)
       for y in S:
        if y in (u,v,w):continue
        K=hull((0,v,w,y))
        add("pairB",intat(K,y)*Vs+(phi(y)-v-w-y-rho*ev(K,u))*es*V(y),a,b,u,v,w,t,y)
    if roles is not None:
     assert not bad,(p,bad)
     return counts,stats
    expected={
       1237:[1025,686,370,853,791,996,1179],
       100279:[32685,28636,15580,54750,996,89505,56273]
    }[p]
    keys=["card","aligned3","V","comparator","triple","pairA","pairB"]
    assert not bad,(p,bad)
    assert [counts[k] for k in keys]==[180,300,600,900,1800,3600,7200]
    assert [stats[k] for k in keys]==expected
    print("external unit physical nine:",p,[counts[k] for k in keys],expected)


def check_unit_ten(p,roots,roles=None):
    ip,hull,ev,card,intat,det,trace,_=helpers(p,roots)
    bad={};stats={};counts={};seenR=set();seenY=set()
    def add(k,v,*role):

        if roles is None and (p==100279) != (k=="kernelV"):return
        v%=p; counts[k]=counts.get(k,0)+1;stats[k]=stats.get(k,1)*v%p
        assert v,(p,k,role)
    def dval(U,x):
        return prod(x-y for y in U if y!=x)%p
    if roles is None:
        roles0=((r,b,[1]+[x for x in roots if x not in (r,b)]) for r,b in permutations(roots,2))
    else:
        roles0=roles
    for r,b,S in roles0:
        T=[0,*S];full=[*T,r]
        omega={x:intat(card(full,x),r) for x in [r,*S]}
        H=hull(T); C={x:intat(H,x) for x in S}
        Jtab={y:{x:intat(card(T,y),x) for x in S} for y in S}
        for a,h in combinations(S,2):
            U=[x for x in S if x not in (a,h)]
            f0=[(Jtab[a][x]*ip(omega[a]*(a-h))+Jtab[h][x]*ip(omega[h]*(h-a)))%p for x in U]
            ell=[(C[U[(i+1)%3]]*f0[(i+2)%3]-C[U[(i+2)%3]]*f0[(i+1)%3])%p for i in range(3)]
            for z in ell:add("kernelC",z,r,b,a,h)
            A=sum(l*x*C[x] for l,x in zip(ell,U))%p
            B=sum(l*x*t for l,x,t in zip(ell,U,f0))%p
            f={x:(B*C[x]-A*t)%p for x,t in zip(U,f0)}
            f[h]=-sum(omega[x]*f[x] for x in U)*ip(omega[h])%p
            add("kernelV",sum(l*sum(t*Jtab[y][x] for y,t in f.items()) for l,x in zip(ell,U)),r,b,a,h)
        for omit in S:
            U=[x for x in S if x!=omit];JP=hull([0,*U]);M=[]
            for x in U:
                a=x*(x-r)*(5*x*x-5*r*x+r*r)%p
                c=x*(x-r)*(14*x**3-21*r*x*x+9*r*r*x-r**3)%p
                M.append([a,c,x*a,x*c])
            zs=[det([[intat(JP,x) if i==j else v for i,v in enumerate(row)]
                     for x,row in zip(U,M)]) for j in range(4)]
            add("CramerDen",det(M),r,b,omit)
            add("CramerCross",zs[0]*zs[3]-zs[1]*zs[2],r,b,omit)
        for t in S:
            B=[x for x in S if x!=t];V=trace(r,t);Lt=card(T,t)
            add("lastZ",omega[t]*(intat(Lt,t)+omega[r]-r+t)*dval(full,t)-omega[r]**2*dval(full,r),r,b,t)
            vx={x:V(x) for x in B};assert all(vx.values())
            f0=[sum(vx[x]*card(T,x)[j] for x in B)%p for j in range(6)]
            den={x:ip(vx[x]*dval(B,x)) for x in B}
            A=sum(den[x]*intat(f0,x) for x in B)%p
            B0=sum(den[x]*intat(Lt,x) for x in B)%p
            add("lastPivot",B0,r,b,t)
            if B0:
                z=-A*ip(B0)%p
                qt=sum(ev(card(B,x),t)*(intat(f0,x)+z*intat(Lt,x))*ip(vx[x]) for x in B)%p
                add("lastP",intat(f0,t)+z*intat(Lt,t)-z*qt,r,b,t)
            for x,y,w in permutations(B,3):
                U=(x,y,w);K=hull([0,x,y,w])
                f=[intat(K,j)*ip(vx[j])%p for j in U]
                add("raw1",f[0]+(w-x)*(f[1]-f[0])*ip(y-x)-f[2],r,b,t,x,y,w)
                L=hull([0,t,x,y]);K1=hull([0,t,x,y,w])
                l=sum(ev(card((x,y),i),t)*intat(L,i)*ip(vx[i]) for i in (x,y))%p
                q=sum(ev(card(U,i),t)*intat(K1,i)*ip(vx[i]) for i in U)%p
                add("raw2",intat(L,t)*q-intat(K1,t)*l,r,b,t,x,y,w)
        for u,v,w,x in permutations(S,4):
            R=(u,v,w);V=(0,u,v,w,x)
            W={j:intat(card(V,j),x) for j in R};assert all(W.values())
            d={i:ip(W[i]*dval(R,i)) for i in R}
            for t in R:
                rk=(u,v,w,x,t)
                if rk not in seenR:
                    seenR.add(rk)
                    add("zeroF5repeat",sum((i-t)*intat(card(V,i),t)*d[i] for i in R if i!=t),*rk)
            y=next(i for i in S if i not in (u,v,w,x));V5=(*V,y)
            a=[sum(i**k*intat(card(V5,i),y)*d[i] for i in R) for k in (0,1)]
            b1=[sum(i**k*card(V5,i)[5]*d[i] for i in R) for k in (0,1)]
            yk=(u,v,w,x,y)
            if yk not in seenY:
                seenY.add(yk)
                add("zeroF5new",a[0]*b1[1]-a[1]*b1[0],*yk)
    if roles is not None:
        return counts,stats
    if p==1237:
        keys=["kernelC","CramerDen","CramerCross","lastZ","lastPivot","lastP","raw1","raw2","zeroF5repeat","zeroF5new"]
        assert [counts[k] for k in keys]==[900,150,150,150,150,150,3600,3600,2520,1800]
        assert [stats[k] for k in keys]==[236,759,1228,849,600,763,596,1030,967,103]
    else:
        assert counts=={"kernelV":300} and stats=={"kernelV":27993}
    print("external unit physical ten:",p,counts,stats)



def binary_linprod(roots,p):
    """Ascending coefficients of the homogeneous product of (A+Bx)."""
    a=[1]
    for x in roots:
        a=[((a[i] if i<len(a) else 0)+x*(a[i-1] if i else 0))%p
           for i in range(len(a)+1)]
    return a


def binary_resultant(F,G,det):
    a,b=len(F)-1,len(G)-1
    return det([[0]*i+F+[0]*(b-1-i) for i in range(b)]+
               [[0]*i+G+[0]*(a-1-i) for i in range(a)])



def check_reverse_unit(p,R):
    """Adjacency and single-copy chronology; fixed geometry is proved in §17.5."""
    inv,hull,ev,card,intat,_,_,_=helpers(p,R)

    def J(P):
        return [0]+[c*inv(j+1)%p for j,c in enumerate(P)]

    def Jpower(k,x):
        return pow(x,k+1,p)*inv(k+1)%p

    def solve(P,M):
        return {y:sum(a*b for a,b in zip(card(P,y),M))*inv(y)%p for y in P}

    labels={"retap":6, "sole":4}
    values={tag:[[] for _ in range(n)] for tag,n in labels.items()}

    def record(tag,k,v):
        v%=p
        assert v,(p,tag,k)
        values[tag][k].append(v)

    live=[0,*R,1]
    G={x:intat(card(live,x),1)*prod(x-y for y in live if x!=y)%p for x in R}
    assert all(G.values())
    for r,s in permutations(R,2):
        S=[x for x in R if x not in (r,s)]
        H=hull([0,*S])
        q,I=J(H),J(J(H))

        # Actual exterior retap: its value at unit and its affine coefficient.
        D=lambda x:ev(q,x)*inv(ev(H,x))%p
        K=(D(s)-D(r))*inv(s-r)%p
        F=lambda x:((1+K)*ev(I,x)-ev(q,x)*D(x))%p
        fr,fs=F(r),F(s)
        rho=G[r]*inv(G[s])%p
        for i,v in enumerate([fr,fs,fs-rho*fr,-r*fs+rho*s*fr,ev(I,r),ev(I,s)]):
            record("retap",i,v)

        # Sole seed-zero unit: genuine cyclic fourths and two physical orders.
        record("sole",0,intat(card([0,r,*S],0),r)-r*inv(12))
        psi=lambda x:(x-r)*(5*x*x-5*r*x+r*r)%p
        for x in S:
            record("sole",1,psi(x))
        for u,v in permutations(S,2):
            scale=u**3*inv(6*psi(u))%p
            d=lambda x:scale*psi(x)%p
            e_u,z_u=3*u*inv(2)%p,u*inv(2)%p
            a=solve((u,v),[Jpower(1,v),Jpower(2,v)+d(v)])
            e_v=(sum(q*x**3 for x,q in a.items())-Jpower(3,v))*inv(d(v))%p
            z_v=sum(q*d(x) for x,q in a.items())*inv(d(v))%p
            E=lambda x:(e_u+(x-u)*(e_v-e_u)*inv(v-u))%p
            Z=lambda x:(z_u+(x-u)*(z_v-z_u)*inv(v-u))%p
            record("sole",2,E(0)-u-v)
            for w in S:
                if w in (u,v):continue
                b=solve((u,v,w),[Jpower(1,w),Jpower(2,w)+d(w),
                                Jpower(3,w)+E(w)*d(w)])
                record("sole",3,sum(q*d(x) for x,q in b.items())-Z(w)*d(w))

    counts={tag:list(map(len,Z)) for tag,Z in values.items()}
    assert counts=={"retap":[30]*6, "sole":[30,120,360,720]}
    products={tag:[prod(z)%p for z in Z] for tag,Z in values.items()}
    expected={
        1237:{"retap":[527,527,449,440,1036,1036],
              "sole":[1066,746,207,1148]},
        100279:{"retap":[72177,72177,14617,83548,41952,41952],
                "sole":[94554,28955,12257,57431]},
    }
    assert products==expected[p],(p,products)
    print("exterior reverse unit:",p,counts,products,flush=True)



def binary_ops(p):
    def add(F,G):
        H=[0]*max(len(F),len(G))
        for i,a in enumerate(F): H[i]+=a
        for i,a in enumerate(G): H[i]+=a
        return [a%p for a in H]

    def mul(F,G):
        H=[0]*(len(F)+len(G)-1)
        for i,a in enumerate(F):
            for j,b in enumerate(G): H[i+j]+=a*b
        return [a%p for a in H]

    def sc(F,a): return [x*a%p for x in F]

    def det3(M):
        d=[0]
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
            v=add(mul(M[1][j],M[2][k]),sc(mul(M[1][k],M[2][j]),-1))
            d=add(d,mul(M[0][i],v))
        return d

    return add,mul,sc,det3


def check_mixed_final(p,R,extra=None):
    """Declared homogeneous gates for the actual two late raw orders."""
    assert p==100279
    I,hull,ev,card,J,det,_,_=helpers(p,R)

    add,mul,sc,det3=binary_ops(p)

    results=[1,1,1]
    cases=0
    for r,omit in permutations(R,2):
        S=[x for x in R if x not in (r,omit)]
        T=[0,*S]
        G={x:J(hull(T),x) for x in S}
        W={x:J(card([*T,r],x),r) for x in [r,*S]}
        assert all(G.values()) and all(W.values())
        def PD(x): return prod(x-y for y in S if y!=x)%p
        kappa=W[r]**2*r*PD(r)%p
        aw={x:kappa*I(x*(x-r)*PD(x))%p for x in S}
        total=sum(W[x]*G[x] for x in S)%p
        JP={x:{y:J(card(T,y),x) for y in S} for x in S}
        for t in S:
            U=[x for x in S if x!=t]
            f={x:sc([1,x],I(W[x]*prod(x-y for y in U if y!=x))) for x in U}
            Jf={x:[0,0] for x in S}
            for x in S:
                for y in U: Jf[x]=add(Jf[x],sc(f[y],JP[x][y]))
            common=det3([[f[x],sc(f[x],x),
                          add(sc(Jf[x],G[t]),sc(Jf[t],-G[x]))] for x in U])
            assert len(common)==4
            if extra is not None:
                extra(r,omit,S,T,G,W,PD,JP,t,U,f,common)

            noncyc=sc(binary_linprod(U,p),total)
            late_proper_first=[0,0]
            for x in U:
                noncyc=add(noncyc,sc([0]+binary_linprod([y for y in U if y!=x],p),
                                      -W[x]*(x-t)*G[x]))
                late_proper_first=add(late_proper_first,sc(f[x],JP[t][x]*I(x)))

            # Unit first. w_x=x*d_x on the proper measuring coordinates.
            # z=w_t is pinned out of the two equations R3+z R2=0 and
            # Q0+z Q1+z^2 Q2=0 without any division by R2 or z.
            w={x:sc(f[x],I(x-t)) for x in U}
            F={x:[0,0] for x in S}
            a=[0,0]
            for y in U:
                a=add(a,sc(w[y],aw[y]))
                for x in S: F[x]=add(F[x],sc(w[y],JP[x][y]))
            R3=det3([[w[x],sc(w[x],x),F[x]] for x in U])
            R2=det3([[w[x],sc(w[x],x),[JP[x][t]]] for x in U])
            h=sc([1,t],I(PD(t)))
            ell=(JP[t][t]+W[r]-r+t)%p
            Q0=mul(h,F[t])
            Q1=add(a,add(sc(h,ell),sc(F[t],-W[t])))
            Q2=(aw[t]-W[t]*ell)%p
            unit_first=add(add(mul(mul(R2,R2),Q0),sc(mul(mul(R2,R3),Q1),-1)),
                           sc(mul(R3,R3),Q2))
            assert [len(z) for z in (noncyc,late_proper_first,unit_first)]==[4,2,7]
            vals=[binary_resultant(common,V,det) for V in (noncyc,late_proper_first,unit_first)]
            assert all(vals),(r,omit,t,vals)
            results=[a*b%p for a,b in zip(results,vals)]
            cases+=1

    assert (cases,results)==(120,[23688,18089,3567])
    print("exterior unit mixed final gates:",p,cases,results)


def check_exterior_two_receiver():
    """Pinned proper roles; remove the exterior by homogeneous elimination."""
    p=100279
    proper=[26138,39768,49844,50436,60512,74142]
    I,hull,ev,card,J,det,_,_=helpers(p,proper)
    add2,mul,sc,_=binary_ops(p)
    def add(*polys):
        result=[]
        for seq in polys:result=add2(result,seq)
        return result
    linprod=lambda roots:binary_linprod(roots,p)
    resultant=lambda a,b:binary_resultant(a,b,det)
    inv=ip=I
    scale=sc
    prime=p
    def power_moment(k,x):return pow(x,k+1,p)*I(k+1)%p
    def taps(labels,rhs):
        return {x:sum(a*b for a,b in zip(card(labels,x),rhs))*I(x)%p for x in labels}

    def pi(k,x):return power_moment(k,x)
    def solve(P,rhs):return {x:sum(a*b for a,b in zip(card(P,x),rhs))*I(x) for x in P}
    def ny(row,dd):return sum(a*x*dd[x] for x,a in row.items())

    F=[]
    def trim(a):
     a=[i%p for i in a]
     while a and a[-1]==0:a.pop()
     return a
    def padd(a,b):
     return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
    def pmul(a,b):
     q=[0]*(len(a)+len(b)-1)
     for i,x in enumerate(a):
      for j,y in enumerate(b):q[i+j]+=x*y
     return trim(q)
    def divrem(a,b):
     a=trim(a);q=[0]*max(0,len(a)-len(b)+1);i=ip(b[-1])
     while len(a)>=len(b):
      k=len(a)-len(b);v=a[-1]*i%p;q[k]=v
      for j,c in enumerate(b):a[j+k]-=v*c
      a=trim(a)
     return trim(q),a
    def prem(a):
     return divrem(a,F)[1]
    class BadUnit(Exception): pass
    class E:
     def __init__(self,x):
      if isinstance(x,E):self.a=x.a
      elif isinstance(x,list):self.a=prem(x)
      else:self.a=trim([x])
     def __add__(self,b):return E(padd(self.a,E(b).a))
     __radd__=__add__
     def __neg__(self):return E([-x for x in self.a])
     def __sub__(self,b):return self+-E(b)
     def __rsub__(self,b):return E(b)+-self
     def __mul__(self,b):return E(pmul(self.a,E(b).a))
     __rmul__=__mul__
     def inv(self):
      a,b=F,self.a;m,n=[],[1]
      while b:
       q,r=divrem(a,b);a,b=b,r;m,n=n,padd(m,[-x for x in pmul(q,n)])
      if len(a)!=1:raise BadUnit(a)
      return E([x*ip(a[0]) for x in m])
     def __truediv__(self,b):return self*E(b).inv()
     def __rtruediv__(self,b):return E(b)*self.inv()

    def sole_cubic(S,V,u,v,w):
        """The actual third proper Nd residual, cleared by (v-h)(w-h)^2."""
        values = {x:ev(V,x) for x in S}
        d_u = u**3*inv(6)%prime
        def cleared(h):
            d = {x:d_u*values[x]*inv(values[u])*(u-h)*inv(x-h)%prime for x in S}
            row_v = taps((u,v),[power_moment(1,v),power_moment(2,v)+d[v]])
            e_v = (sum(a*x**3 for x,a in row_v.items())-power_moment(3,v))*inv(d[v])
            z_v = sum(a*d[x] for x,a in row_v.items())*inv(d[v])
            e_w = (3*u*inv(2)+(e_v-3*u*inv(2))*(w-u)*inv(v-u))%prime
            z_w = (u*inv(2)+(z_v-u*inv(2))*(w-u)*inv(v-u))%prime
            row_w = taps((u,v,w),[power_moment(1,w),power_moment(2,w)+d[w],
                                 power_moment(3,w)+e_w*d[w]])
            return (sum(a*d[x] for x,a in row_w.items())-z_w*d[w])*(v-h)*(w-h)**2%prime
        samples = (0,1,2,3)
        result = add(*(scale(card(samples,h),cleared(h)) for h in samples))
        assert result[3] and ev(result,4)==cleared(4)
        return result

    live=[0,*proper,1]
    gP={x:J(card(live,x),1)*prod(x-y for y in live if x!=y)%p for x in proper}
    assert all(gP.values())

    def two_receiver(r,s,S):
        T=[0,*S]
        ratio=gP[r]*s*I(gP[s]*r)%p
        Lr,Ls=[card([*T,r,s],y) for y in (r,s)]
        d0r,d0s=J(Lr,s),J(Ls,s)
        d1r,d1s=J(Lr,r),J(Ls,r)
        def bridge(f):
            fr,fs=ev(f,r),ev(f,s)
            A=(J(f,s)-d0r*fr-d0s*fs)%p
            B=(J(f,r)-d1r*fr-d1s*fs)%p
            return [(s*A-r*ratio*B)%p,(-A+ratio*B)%p]
        return bridge

    counts=[0]*8
    receipt=[1]*8
    def record(i,value):
        assert value%p,(i,value)
        receipt[i]=receipt[i]*value%p
        counts[i]+=1

    def mixed(r,s,S,T,G,W,PD,JP,t,U,f,common):
        nonlocal F

        for u,v in permutations(U,2):
            h0=2*u**3*W[u]*PD(u)*(v-u*I(2))%p
            h1=v**3*(v-2*u)*W[v]*PD(v)%p
            record(0,resultant(common,add(sc([1,v],h0),sc([1,u],h1))))
        for u,v,w in permutations(S,3):
            if t not in (u,v):continue
            L=(u,v,w)
            prodT=lambda y:prod(y-z for z in L if y!=z)
            K=hull([0,*L])
            q=-v**3*(v-2*u)*I(2*u**3*(v-u*I(2)))%p
            a=(J(K,u)*I(prodT(u))+J(K,v)*I(q*prodT(v)))%p
            b=J(K,w)*I(prodT(w))%p
            k=v if t==u else u
            c=b*I(W[k]*PD(k)*(q if t==u else 1))%p
            a=a*I(W[w]*PD(w))%p
            record(1,resultant(common,add(sc([1,w],a),sc([1,k],c))))
        K=hull([0,*U])
        g=[0,0,0]
        for x in U:
            g=add(g,sc(linprod([y for y in U if y!=x]),W[x]*(x-t)*J(K,x)))
        record(2,resultant(common,g))
        F=common[::-1];Z=E([0,1])
        record(3,common[0])
        for u,v,w in permutations(S,3):
            if t not in (u,v,w):continue
            L=(u,v,w)
            K=hull([0,*L])
            Jt={x:J(K,x)*ip(prod(x-y for y in L if y!=x))%p for x in L}
            dbar={x:(Z+x)*ip(W[x]*PD(x)) for x in L if x!=t}
            dbar[t]=-Jt[t]/sum(Jt[x]/h for x,h in dbar.items())
            du=u**3*ip(6)%p
            d0={x:du*dbar[x]/dbar[u]*u*ip(x) for x in L}
            a_u={u:E(u*ip(2))}
            a_v=solve((u,v),[E(pi(1,v)),pi(2,v)+d0[v]])
            Ev=(sum(a*x**3 for x,a in a_v.items())-pi(3,v))/d0[v]
            Ef=lambda x:3*u*ip(2)+(x-u)*(Ev-3*u*ip(2))*ip(v-u)
            a_w=solve(L,[E(pi(1,w)),pi(2,w)+d0[w],pi(3,w)+Ef(w)*d0[w]])
            a_0=solve(L,[E(0),E(1),Ef(0)])
            ground=ny(a_0,d0)-sum(ev(card(L,x),0)*ny(a,d0)/d0[x]
                                  for x,a in zip(L,(a_u,a_v,a_w)))
            ground.inv()  # denominator-free norm must be a unit
            # determinant of multiplication in the cubic quotient
            cols=[(ground*E([0]*i+[1])).a+[0]*3 for i in range(3)]
            norm=det([[col[i] for col in cols] for i in range(3)])
            assert norm
            record(4,norm)

        bridge=two_receiver(r,s,S)
        f0=[add(*(sc(card(T,x),f[x][k]) for x in U)) for k in range(2)]
        D=[[0,0] for _ in range(3)]
        for x in U:
            other=[y for y in U if y!=x]
            hp=mul([other[0],-1],[other[1],-1])
            for j,v in enumerate(hp):
                D[j]=add(D[j],sc(f[x],v*JP[t][x]))
        for y in S:
            l0,l1=map(list,zip(*(bridge(mul(poly,[-y,1])) for poly in f0)))
            E3=add(mul(D[0],mul(l1,l1)),sc(mul(D[1],mul(l0,l1)),-1))
            E3=add(E3,mul(D[2],mul(l0,l0)))
            assert len(common)==len(E3)==4
            record(7,resultant(common,E3))

    check_mixed_final(p,proper,extra=mixed)
    for r,s in permutations(proper,2):
        S=[x for x in proper if x not in (r,s)]
        bridge=two_receiver(r,s,S)
        V=[0,-r**3,6*r*r,-10*r,5]
        values={x:ev(V,x) for x in S}
        assert all(values.values())
        gates=[bridge(mul(V,hull(pair))) for pair in combinations(S,2)]
        for u,v in permutations(S,2):
            record(5,v-u*I(2)+v**3*(v-2*u)*values[u]*I(2*u**3*values[v]))
        for u,v,w,x in permutations(S):
            cubic=sole_cubic(S,V,u,v,w)
            for l0,l1 in gates:
                record(6,sum(c*(-l0)**i*l1**(3-i) for i,c in enumerate(cubic)))
    assert counts==[720,1440,120,120,2160,360,4320,480]
    assert receipt==[92741,78021,486,38723,6579,10876,28792,68155]
    print("exterior early and two-receiver masks:",p,counts,receipt,flush=True)

def check_exterior_adjacent():
    """The adjacent 11/12 actual read; its exterior clock is eliminated."""
    p=100279
    proper=[26138,39768,49844,50436,60512,74142]
    inv,hull,ev,card,J,det,_,_=helpers(p,proper)
    counts=[0]*11
    products=[1]*11

    def check(i,value,role):
        value %= p
        assert value,(i,role)
        counts[i] += 1
        products[i] = products[i]*value%p

    def prim(f):return [0]+[a*inv(i+1)%p for i,a in enumerate(f)]
    def moment(k,x):return x**(k+1)*inv(k+1)%p
    def solve(S,rhs):
        return {x:sum(a*b for a,b in zip(card(S,x),rhs))*inv(x)%p for x in S}

    for r,s in permutations(proper,2):
        S=[x for x in proper if x not in (r,s)]
        T=[0,*S]
        H=hull(T)
        q,I=prim(H),prim(prim(H))
        def diagonal(x):return ev(q,x)*inv(ev(H,x))%p
        K=(diagonal(s)-diagonal(r))*inv(s-r)%p
        def F(x):return ((1+K)*ev(I,x)-ev(q,x)*diagonal(x))%p
        check(0,F(r),(r,s))
        check(1,F(s),(r,s))
        rho=F(s)*inv(F(r))%p
        Lr,Ls=[card([*T,r,s],y) for y in (r,s)]
        def ell(f):
            fr,fs=ev(f,r),ev(f,s)
            def corrected(x):return J(f,x)-fr*J(Lr,x)-fs*J(Ls,x)
            return (corrected(s)-rho*corrected(r))%p

        ellx={x:ell(card(T,x)) for x in S}
        omega={x:J(card([*T,r],x),r) for x in S}
        for x in S:check(2,ellx[x],(r,s,x))
        check(3,ell([0,-r**3,6*r*r,-10*r,5]),(r,s))
        for t in S:
            U=[x for x in S if x!=t]
            den={x:inv(omega[x]*prod(x-y for y in U if y!=x)) for x in U}
            M=[[sum(ellx[x]*x**(j+k)*den[x] for x in U)
                for k in range(2)] for j in range(2)]
            check(4,det(M),(r,s,t))
        aligned=[[omega[x] for x in S],
                 [ellx[x] for x in S],
                 [x*ellx[x] for x in S],
                 [sum(ellx[y]*J(card(T,x),y) for y in S) for x in S]]
        check(5,det(aligned),(r,s))

        for u,v,w,x in permutations(S):
            roles=(r,s,u,v,w,x)
            active=(u,v,w)
            L={i:card(T,i) for i in active}
            W={i:J(L[i],x) for i in active}
            cubes={i:inv(W[i]*prod(i-j for j in active if j!=i)) for i in active}
            for t in active:
                check(6,sum((i-t)*J(L[i],t)*cubes[i] for i in active),(*roles,t))
                check(7,prod(W.values()),(*roles,t))

            # Two active heads: the actual first clean row w fixes the cube ratio.
            aw=solve((u,v,w),[moment(k,w) for k in (1,2,3)])
            au={u:u*inv(2)}
            av=solve((u,v),[moment(1,v),moment(2,v)])
            du=u**3*inv(6)%p
            dv=-aw[u]*du*inv(aw[v])%p
            d={u:du,v:dv,w:0,x:0}
            E={u:3*u*inv(2),v:(sum(a*i**3 for i,a in av.items())-moment(3,v))*inv(dv)%p}
            K4=hull([0,u,v,w])
            Zw=sum(a*(i-u)*d[i] for i,a in aw.items())%p
            c=-J(K4,w)*inv(Zw)%p
            for t,at in ((u,au),(v,av)):
                ar=solve((u,v,w),[0,1,E[t]])
                raw_Z=sum((i-t)*d[i]*a for i,a in ar.items())
                seed_Z=sum((i-t)*d[i]*a for i,a in at.items())*inv(d[t])
                check(8,J(K4,t)*inv(d[t])+c*(seed_Z-raw_Z),(*roles,t))

            slots=(u,v,w,x)
            M=[[i**k for i in slots] for k in (1,2,3)]+[[d[i] for i in slots]]
            rhs=[moment(k,x) for k in (1,2,3)]+[0]
            piv=det(M)
            check(9,piv,roles)
            ax=[det([[b if j==k else a for j,a in enumerate(row)]
                     for row,b in zip(M,rhs)])*inv(piv)%p for k in range(4)]
            Zx=sum(a*(i-u)*d[i] for i,a in zip(slots,ax))
            check(10,ax[-1]*ev(K4,x)-J(K4,x)-c*Zx,roles)

    assert counts==[30,30,120,30,120,30,2160,2160,1440,720,720]
    assert products==[72177,72177,30162,16990,74087,29427,37191,37236,69836,4954,28964]
    print("exterior adjacent rank and taps:",p,counts,products,flush=True)

def early_typed_provider(p,inv,ev,card,det):
    """Run the existing typed current-column loops on a supplied measured set."""
    import ast
    path=Path(__file__).with_name("dirk14-twelve-dead-leading-triple-replay.py")
    source=path.read_text()
    tree=ast.parse(source)
    cross=next(node for node in tree.body if isinstance(node,ast.FunctionDef)
               and node.name=="crossing_response")
    crossing=compile(ast.Module(body=[cross],type_ignores=[]),str(path),"exec")
    typed=compile(source[source.index("def typed_scalar"):source.index("assert typed_counts==")],
                  str(path),"exec")
    geom=source[source.index("zero_pool_count=0"):source.index("assert (zero_pool_count,zero_pool_product)")]
    assert geom.count("live_labels=[1]+proper\n")==1
    geom=compile(geom.replace("live_labels=[1]+proper\n",""),str(path),"exec")
    def check(S):
        ctx={"p":p,"I":inv,"det":det,"at":ev,
             "dot":lambda a,b:sum(x*y for x,y in zip(a,b))%p,
             "J":lambda f:[0]+[a*inv(i+1)%p for i,a in enumerate(f)],
             "card":lambda nodes:[card(nodes,x) for x in nodes],
             "permutations":permutations,"live_labels":S}
        exec(crossing,ctx)
        exec(typed,ctx)
        exec(geom,ctx)
        return (ctx["typed_counts"],
                [*ctx["typed_products"],ctx["typed_last_det"],*ctx["typed_last"]],
                ctx["zero_pool_count"],ctx["zero_pool_product"])
    return check


def check_exterior_early_adjacent():
    """Insert the actual adjacent retap in the published early receiver banks."""
    p=100279
    R=[26138,39768,49844,50436,60512,74142]
    inv,hull,ev,card,J,det,_,_=helpers(p,R)
    assert {(1-x)%p for x in R}==set(R)
    counts={}
    products={}
    def record(k,value,role):
        value %= p
        assert value,(k,role)
        counts[k]=counts.get(k,0)+1
        products[k]=products.get(k,1)*value%p
    def prim(f):return [0]+[a*inv(i+1)%p for i,a in enumerate(f)]
    live=[0,*R,1]
    G={x:J(card(live,x),1)*prod(x-y for y in live if x!=y)%p for x in R}
    assert all(G.values())
    roles=[]
    typed=early_typed_provider(p,inv,ev,card,det)
    tc=[0]*5
    tp=[1]*8
    gc,gp=0,1
    for r,s in permutations(R,2):
        a,b=(1-s)%p,(1-r)%p
        H=hull([0,*[x for x in R if x not in (r,s)]])
        q,I=prim(H),prim(prim(H))
        def diagonal(x):return ev(q,x)*inv(ev(H,x))%p
        K=(diagonal(s)-diagonal(r))*inv(s-r)%p
        def F(x):return ((1+K)*ev(I,x)-ev(q,x)*diagonal(x))%p
        rho=G[r]*inv(G[s])%p
        Fr,Fs=F(r),F(s)
        den=(r*Fs-rho*s*Fr)%p
        record("retap leader",den,(r,s))
        xi=r*s*(Fs-rho*Fr)*inv(den)%p
        record("retap disjoint",prod(xi-x for x in live),(r,s))
        S=[(1-xi)%p]+[x for x in R if x not in (a,b)]
        roles.append((a,b,S))
        T=[*S,a]
        for t,u in combinations(S,2):
            w=hull([0,a,t,u])
            m=[J([0]*j+w,a) for j in range(3)]
            record("signed Gram",m[0]*m[2]-m[1]**2,(a,b,t,u))
        for x,y in permutations(T,2):
            record("half factor",x-2*y,(a,b,x,y))
        for x in T:
            for k in range(5):
                for U in combinations([y for y in T if y!=x],k):
                    nodes=[0,x,*U]
                    record("short hull",J(hull(nodes),x),(a,b,x,U))
                    for y in nodes:
                        record("short cardinal",J(card(nodes,y),x),(a,b,x,U,y))
        n,norms,m,g=typed(S)
        tc=[x+y for x,y in zip(tc,n)]
        tp=[x*y%p for x,y in zip(tp,norms)]
        gc+=m
        gp=gp*g%p

    c9,v9=check_unit_nine(p,R,roles=roles)
    k9=["card","aligned3","V","comparator","triple","pairA","pairB"]
    assert [c9[k] for k in k9]==[180,300,600,900,1800,3600,7200]
    assert [v9[k] for k in k9]==[88321,87662,63706,55493,60031,94817,50581]
    c10,v10=check_unit_ten(p,R,roles=roles)
    k10=["kernelC","kernelV","CramerDen","CramerCross","lastZ","lastPivot",
         "lastP","raw1","raw2","zeroF5repeat","zeroF5new"]
    assert [c10[k] for k in k10]==[900,300,150,150,150,150,150,3600,3600,5400,1800]
    assert [v10[k] for k in k10]==[46956,30101,91228,69167,2725,9551,17065,58982,76915,19299,84758]
    k=["retap leader","retap disjoint","signed Gram","half factor","short hull","short cardinal"]
    assert [counts[x] for x in k]==[30,30,300,900,5580,24660]
    assert [products[x] for x in k]==[83548,37458,93427,6463,39050,100190]
    assert tc==[600,2400,1800,1800,3600]
    assert tp==[24473,96243,40603,57688,42673,91590,91590,88913]
    assert (gc,gp)==(7200,51849)
    print("early adjacent exterior roles:",p,counts,products,flush=True)
    print("early adjacent exterior banks:",[v9[k] for k in k9],[v10[k] for k in k10],tc,tp,gc,gp,flush=True)

def check_exterior_reverse_rank():
    """Actual paid raw-zero seventh lifts and the strict sixth rank cut."""
    p=100279
    R=[26138,39768,49844,50436,60512,74142]
    I,hull,ev,card,J,det,_,_=helpers(p,R)
    add,mul,sc,_=binary_ops(p)
    def primitive(f):return [0]+[x*I(1+i)%p for i,x in enumerate(f)]
    leak=1
    products=[1]*4
    count=0
    for r,s in permutations(R,2):
        S=[i for i in R if i not in (r,s)]
        T=[0,*S]
        H=hull(T);q=primitive(H);psi=primitive(mul(H,[-r,1]))
        assert J(q,r)
        cardinals=[card(T,i) for i in S]
        Q=[ev(q,i) for i in S]
        omega=J(card([*T,r],r),r)
        def advance(f):
            c=(J(f,r)-omega*ev(f,r))%p
            return [(J(q,r)*J(f,x)+c*ev(psi,x))%p for x in S]
        fq=[0]
        for f,v in zip(cardinals,Q): fq=add(fq,sc(f,v))
        W=[[a,x*a,b] for x,a,b in zip(S,Q,advance(fq))]
        minors=[det(W[:j]+W[j+1:]) for j in range(4)]
        assert all(minors)
        leak=leak*prod(minors)%p
        ell=[(-1)**j*m%p for j,m in enumerate(minors)]
        def row(v):return sum(a*b for a,b in zip(ell,v))%p
        A=[ell,[a*x%p for a,x in zip(ell,S)],[row(advance(f)) for f in cardinals]]
        checks=[det([[row[j] for j in L] for row in A]) for L in combinations(range(4),3)]
        assert all(checks)
        products=[a*b%p for a,b in zip(products,checks)]
        count+=1
    assert (count,leak,products)==(30,2183,[20560,59973,12061,48126])
    print("exterior reverse raw-rank:",p,count,leak,products)


def check_fully_shared_weighted_suffix():
    """Pinned three- and four-seed lifts with their actual current-row gauges."""
    p=100279
    proper=[26138,39768,49844,50436,60512,74142]
    roles=[1,*proper]
    inv,hull,ev,card,J,det,_,_=helpers(p,proper)
    add,mul,scale,_=binary_ops(p)

    def trim(f):
        f=[x%p for x in f]
        while f and not f[-1]:f.pop()
        return f

    def gcd(f,g):
        f,g=trim(f),trim(g)
        while g:
            il=inv(g[-1])
            while len(f)>=len(g):
                k=len(f)-len(g);z=f[-1]*il%p
                for j,c in enumerate(g):f[k+j]-=z*c
                f=trim(f)
            f,g=g,f
        return scale(f,inv(f[-1])) if f else []

    for m in (4,3):
        n=[0,0];products=[1]*(8 if m==4 else 2)
        nc=[0]*3;current=[1]*(4 if m==4 else 5)
        for S in combinations(roles,m):
            H=hull([0,*S])
            L={x:card([0,*S],x) for x in S}
            f=[]
            for x in S:f=add(f,scale(L[x],J(H,x)))
            W=[[J(H,x),x*J(H,x),J(f,x)] for x in S]
            T=[[J(L[x],y) for x in S] for y in S]
            M=[list(row[:3]) for row in zip(*W)]
            a=det(M)
            assert a
            if m==4:
                c=[det(W[:j]+W[j+1:]) for j in range(4)]
                e=[(-1)**j*v%p for j,v in enumerate(c)]
                B=[e,[x*u%p for x,u in zip(S,e)],
                   [sum(e[i]*T[i][j] for i in range(m))%p for j in range(m)]]
                d=[det([[row[j] for j in U] for row in B])
                   for U in combinations(range(m),3)]
                values=c+d
            else:
                values=[a]
            assert all(values)
            if m==4:products=[x*y%p for x,y in zip(products,values)]
            else:products[1 in S]=products[1 in S]*a%p
            n[1 in S]+=1

            for w in [x for x in roles if x not in S]:
                q=J(H,w)
                rhs=[q,w*q,J(f,w)]
                c0=[det([[rhs[i] if j==k else v for j,v in enumerate(row)]
                         for i,row in enumerate(M)])*inv(a)%p for k in range(3)]
                ell=[[v] for v in c0]
                if m==4:ell=[[v,u] for v,u in zip([*c0,0],e)]
                alpha=[scale(ell[j],x-w) for j,x in enumerate(S)]
                gamma=[]
                for j,x in enumerate(S):
                    row=[-J(L[x],w)]
                    for i in range(m):row=add(row,scale(ell[i],T[i][j]))
                    gamma.append(row)
                minors=[trim(add(mul(alpha[i],gamma[j]),scale(mul(alpha[j],gamma[i]),-1)))
                        for i,j in combinations(range(m),2)]
                if m==4:
                    assert all(len(f)<=3 for f in minors)
                    lead=next(f[2] for f in minors if len(f)==3)
                    rem=[]
                    for f in minors:rem=gcd(rem,f)
                    assert rem==[1]
                    values=[a,q,lead,e[-1]]
                else:
                    assert all(len(f)==1 and f[0] for f in minors)
                    values=[a,q,*[f[0] for f in minors]]
                assert all(values)
                current=[x*y%p for x,y in zip(current,values)]
                nc[1 if w==1 else 2 if 1 in S else 0]+=1
        assert (n,products,nc,current)=={
            4:([15,20],[32555,84426,51503,51196,92455,100024,19699,7604],
               [30,15,60],[88886,88950,58754,11393]),
            3:([20,15],[59025,10437],[60,20,60],[25545,15420,45465,16695,14850]),
        }[m]
        print("fully shared weighted suffix:",p,m,n,products,nc,current)


def check_fully_shared_fourth_boundary():
    """Actual first-raw moments in the two clock-cyclic orders."""
    p=100279
    R=[1,26138,39768,49844,50436,60512,74142]
    I,H,ev,L,J,det,_,_=helpers(p,R[1:])

    def m(k,x):return x**(k+1)*I(k+1)%p
    def row(S,M):return {x:sum(a*b for a,b in zip(L(S,x),M))*I(x)%p for x in S}
    def delta(taps,x,k):
        return (sum(a*y**k for y,a in taps.items())-m(k,x))%p

    count=0;products=[1,1];unit=[0]*4
    for u,v,x in permutations(R,3):
        U=[u,v,x];H3=H([0,*U])
        au={u:u*I(2)%p}
        for theta,eta in permutations([z for z in R if z not in U],2):
            a0={y:J(H3,y)*I((y-theta)*(y-eta))%p for y in U}
            assert all(a0.values()),(U,theta,eta,a0)
            scale=u**3*I(6*a0[u])
            d={y:z*scale%p for y,z in a0.items()}
            av=row([u,v],[m(1,v),m(2,v)+d[v]])
            Eu=3*u*I(2)%p
            Ev=delta(av,v,3)*I(d[v])%p
            def E(y):return (Eu+(y-u)*(Ev-Eu)*I(v-u))%p
            early=(E(theta)-u-v)%p
            Zu=u*I(2)%p
            Zv=sum(a*d[i] for i,a in av.items())*I(d[v])%p
            def Z(y):return (Zu+(y-u)*(Zv-Zu)*I(v-u))%p
            ax=row(U,[m(1,x),m(2,x)+d[x],m(3,x)+E(x)*d[x]])
            Q={y:sum(a*i*d[i] for i,a in rr.items())*I(d[y])%p
               for y,rr in ((u,au),(v,av),(x,ax))}
            ar=row(U,[0,1,E(theta)])
            late=(sum(a*(i-theta)*d[i] for i,a in ar.items())
                  -sum(val*ev(L(U,y),theta) for y,val in Q.items())+theta*Z(theta))%p
            assert early and late,(U,theta,eta)
            products=[products[0]*early%p,products[1]*late%p]
            count+=1
            unit[0 if 1 in U else 1 if 1==theta else 2 if 1==eta else 3]+=1
    assert (count,products,unit)==(2520,[64998,90247],[1080,360,360,720])
    print("six-shared dead-origin fourth-weighted cyclic:",p,count,unit,products)


def check_six_shared_zero_first_ninth():
    p=100279
    S=[26138,39768,49844,50436,60512,74142]
    inv,hull,_,_,J,_,_,_=helpers(p,S)
    counts=[0]*4
    powers=[1]*4
    primitive_product=1
    for b in S:
        U=[x for x in S if x!=b]
        P=hull([0,*U])
        q={x:J(P,x) for x in U}
        assert all(q.values())
        primitive_product=primitive_product*prod(q.values())%p
        for k in range(4):
            v=sum(q[x]*inv(x**(k+1)*prod(x-y for y in U if y!=x)) for x in U)%p
            assert v,(b,k)
            counts[k]+=1
            powers[k]=powers[k]*v%p
    assert primitive_product==41952 and counts==[6]*4 and powers==[99504,64358,60104,26385]
    print("zero-first ninth monomial cut:",p,primitive_product,counts,powers)

if __name__=="__main__":
    import sys
    if sys.argv[1:]==["--six-shared-zero-first-ninth"]:
        check_six_shared_zero_first_ninth()
        raise SystemExit(0)
    if sys.argv[1:]==["--fully-shared-weighted-suffix"]:
        check_fully_shared_weighted_suffix()
        check_fully_shared_fourth_boundary()
        raise SystemExit(0)
    if sys.argv[1:]==["--exterior-reverse-rank"]:
        check_exterior_reverse_rank()
        raise SystemExit(0)
    if sys.argv[1:]==["--exterior-two-receiver"]:
        check_exterior_two_receiver()
        check_exterior_adjacent()
        check_exterior_early_adjacent()
        raise SystemExit(0)
    if sys.argv[1:]==["--reverse-unit"]:
        for p,R in ((1237,[184,435,507,731,803,1054]),
                    (100279,[26138,39768,49844,50436,60512,74142])):
            check_reverse_unit(p,R)
        check_mixed_final(p,R)
        raise SystemExit(0)
    for p,R in ((1237,[184,435,507,731,803,1054]),
                (100279,[26138,39768,49844,50436,60512,74142])):
        check_seven(p,R)
        check_zero_diagonal_eight(p,R)
        check_unit_nine(p,R)
        check_unit_ten(p,R)
    check_cyclic_eight()
