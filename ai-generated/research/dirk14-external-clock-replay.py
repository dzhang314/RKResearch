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


if __name__=="__main__":
    for p,R in ((1237,[184,435,507,731,803,1054]),
                (100279,[26138,39768,49844,50436,60512,74142])):
        check_seven(p,R)
        check_zero_diagonal_eight(p,R)
        check_unit_nine(p,R)
        check_unit_ten(p,R)
    check_cyclic_eight()
