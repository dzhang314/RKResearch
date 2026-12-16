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


def check_unit_nine(p,roots):
    ip,hull,ev,card,intat,det,trace,ph=helpers(p,roots)
    bad={}; stats={}; counts={}
    def add(k,val,*args):
     val%=p
     stats[k]=stats.get(k,1)*val%p
     counts[k]=counts.get(k,0)+1
     if not val:bad.setdefault(k,[]).append(args)
    for a,b in permutations(roots,2):
     S=[1]+[x for x in roots if x not in (a,b)]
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
    expected={
       1237:[1025,686,370,853,791,996,1179],
       100279:[32685,28636,15580,54750,996,89505,56273]
    }[p]
    keys=["card","aligned3","V","comparator","triple","pairA","pairB"]
    assert not bad,(p,bad)
    assert [counts[k] for k in keys]==[180,300,600,900,1800,3600,7200]
    assert [stats[k] for k in keys]==expected
    print("external unit physical nine:",p,[counts[k] for k in keys],expected)


def check_unit_ten(p,roots):
    ip,hull,ev,card,intat,det,trace,_=helpers(p,roots)
    bad={};stats={};counts={};seenR=set();seenY=set()
    def add(k,v,*role):

        if (p==100279) != (k=="kernelV"):return
        v%=p; counts[k]=counts.get(k,0)+1;stats[k]=stats.get(k,1)*v%p
        assert v,(p,k,role)
    def dval(U,x):
        return prod(x-y for y in U if y!=x)%p
    for r,b in permutations(roots,2):
        S=[1]+[x for x in roots if x not in (r,b)]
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
    """Adjacency and actual reverse suffix guards with one exterior unit."""
    inv,hull,ev,card,intat,det,_,_=helpers(p,R)

    def J(P):
        return [0]+[c*inv(j+1)%p for j,c in enumerate(P)]

    def Jpower(k,x):
        return pow(x,k+1,p)*inv(k+1)%p

    def solve(P,M):
        return {y:sum(a*b for a,b in zip(card(P,y),M))*inv(y)%p for y in P}

    labels={
        "retap":6, "proper":5, "late":3, "sole":4,
    }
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
        T=[0,*S]
        W={x:intat(card([*T,r],x),r) for x in [r,*S]}
        assert all(W.values())
        H=hull(T)
        q,I=J(H),J(J(H))

        # Actual exterior retap: its value at unit and its affine coefficient.
        D=lambda x:ev(q,x)*inv(ev(H,x))%p
        K=(D(s)-D(r))*inv(s-r)%p
        F=lambda x:((1+K)*ev(I,x)-ev(q,x)*D(x))%p
        fr,fs=F(r),F(s)
        rho=G[r]*inv(G[s])%p
        for i,v in enumerate([fr,fs,fs-rho*fr,-r*fs+rho*s*fr,ev(I,r),ev(I,s)]):
            record("retap",i,v)

        # Proper two-active rank and common binary resultant.
        C={x:intat(H,x) for x in S}
        assert all(C.values())
        JP={x:{y:intat(card(T,y),x) for y in S} for x in S}
        record("proper",0,W[r])
        for a,b in combinations(S,2):
            u,v=[x for x in S if x not in (a,b)]
            F=lambda x:(JP[x][a]*inv(W[a]*(a-b))+JP[x][b]*inv(W[b]*(b-a)))%p
            record("proper",1,C[u]*F(v)-C[v]*F(u))
        Wp={x:W[x]*prod(x-y for y in S if y!=x)%p for x in S}
        P3,P4=[0]*4,[0]*5
        for x in S:
            fac=binary_linprod([y for y in S if y!=x],p)
            for i,c in enumerate(fac):
                P3[i]=(P3[i]+W[x]*C[x]*c)%p
            for j in (0,1):
                v=W[x]*sum(y**j*JP[x][y]*inv(Wp[y]) for y in S)%p
                for i,c in enumerate(fac):
                    P4[i+j]=(P4[i+j]+v*c)%p
        record("proper",4,binary_resultant(P3,P4,det))

        # Four true sixth reads when an active late axis cannot be kept.
        record("late",0,prod(W.values()))
        f=[0,-r**3,6*r*r,-10*r,5]
        record("late",1,det([[ev(f,x),x*ev(f,x),x*x*ev(f,x),intat(f,x)] for x in S]))
        for t in S:
            B=[x for x in S if x!=t]
            Jft=sum(JP[t][x]*inv(W[x]*prod(x-y for y in B if y!=x)) for x in B)
            record("late",2,Jft)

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

    for r in R:
        V=lambda x:x*(x-r)*(5*x*x-5*r*x+r*r)%p
        for x,y in combinations([q for q in R if q!=r],2):
            P=hull([0,x,y])
            px,py=intat(P,x),intat(P,y)
            assert px and py
            record("proper",2,px*V(y)-py*V(x))
            record("proper",3,px*intat([0]+P,y)-py*intat([0]+P,x))
    counts={tag:list(map(len,Z)) for tag,Z in values.items()}
    assert counts=={
        "retap":[30]*6, "proper":[30,180,60,60,30],
        "late":[30,30,120], "sole":[30,120,360,720],
    }
    products={tag:[prod(z)%p for z in Z] for tag,Z in values.items()}
    expected={
        1237:{"retap":[527,527,449,440,1036,1036],
              "proper":[1062,383,131,1090,948],
              "late":[912,407,730], "sole":[1066,746,207,1148]},
        100279:{"retap":[72177,72177,14617,83548,41952,41952],
                "proper":[84654,39316,37402,39478,78607],
                "late":[67471,32164,47950], "sole":[94554,28955,12257,57431]},
    }
    assert products==expected[p],(p,products)
    print("exterior reverse unit:",p,counts,products,flush=True)



def check_mixed_final(p,R):
    """Declared homogeneous gates for the actual two late raw orders."""
    assert p==100279
    I,hull,ev,card,J,det,_,_=helpers(p,R)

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


if __name__=="__main__":
    import sys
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
