
def grid(x,r):
    v=x*p2(r);n,k=divmod(v.numerator,v.denominator)
    if 2*k>v.denominator or (2*k==v.denominator and n%2):n+=1
    return Q(n)*p2(-r)
def ceilq(x):return -((-x.numerator)//x.denominator)
def floorq(x):return x.numerator//x.denominator
def dyadic(x):return (x.denominator&(x.denominator-1))==0
def fits(x,q):
    if not dyadic(x):return False
    n=abs(x.numerator)
    if not n:return True
    while n%2==0:n//=2
    return n.bit_length()<=q
def clocks(A):return [sum(r,Q(0)) for r in A]
def data(A,b):return clocks(A),[sum((abs(x) for x in r),Q(0)) for r in A]
def moments(A,b):return sum(b,Q(0)),dot(clocks(A),b)
def support(A,b):
    B=[i for i,x in enumerate(b) if x];I=[i for i in B if any(A[i])]
    return B,I
def active_tap(A,i):return next(j for j,x in enumerate(A[i]) if x)
def flat(A,b):return [*b,*[x for r in A for x in r]]
def absdist(A,b,C,d):return max((abs(x-y) for x,y in zip(flat(A,b),flat(C,d))),default=Q(0))
def reldist(A,b,C,d):
    a=flat(A,b);z=flat(C,d)
    assert all(bool(x)==bool(y) for x,y in zip(a,z))
    return max((abs((x-y)/y) for x,y in zip(a,z) if y),default=Q(0))

# Joint real relative-box extrema and rational witness.
def extremes(A,b,e,moveA=True,moveB=True):
    c,L=data(A,b)
    if not moveA:L=[Q(0)]*len(b)
    l=[x-e*abs(x) if moveB else x for x in b]
    cap=[2*e*abs(x) if moveB else Q(0) for x in b]
    mass=1-sum(l,Q(0))
    if mass<0 or mass>sum(cap,Q(0)):return None
    low=[x-e*(1 if y>0 else -1 if y<0 else 0)*z for x,y,z in zip(c,b,L)]
    high=[x+e*(1 if y>0 else -1 if y<0 else 0)*z for x,y,z in zip(c,b,L)]
    def choose(slopes,rev):
        v=l.copy();r=mass
        for j in sorted(range(len(b)),key=lambda k:slopes[k],reverse=rev):
            d=min(r,cap[j]);v[j]+=d;r-=d
        assert r==0
        return v
    bm=choose(low,False);bp=choose(high,True)
    return dot(bm,low),dot(bp,high),bm,bp,low,high
def feasible(A,b,e,moveA=True,moveB=True):
    E=extremes(A,b,e,moveA,moveB)
    return E is not None and E[0]<=Q(1,2)<=E[1]
def witness(A,b,e):
    a,z,bm,bp,cm,cp=extremes(A,b,e);v=Q(1,2)
    assert a<=v<=z
    w=dot(bp,cm)
    if v<=w:
        t=Q(0) if w==a else (v-a)/(w-a)
        B=[x+t*(y-x) for x,y in zip(bm,bp)];C=cm
    else:
        t=(v-w)/(z-w);B=bp;C=[x+t*(y-x) for x,y in zip(cm,cp)]
    c,L=data(A,b);AA=[]
    for i,r in enumerate(A):
        d=(C[i]-c[i])/L[i] if L[i] else Q(0)
        assert abs(d)<=e;AA.append([x+d*abs(x) for x in r])
    assert moments(AA,B)==(Q(1),Q(1,2)) and reldist(AA,B,A,b)<=e
    return AA,B
def brute_extrema(A,b,e):
    c,L=data(A,b);n=len(b);l=[x-e*abs(x) for x in b];h=[x+e*abs(x) for x in b];vals=[]
    for j in range(n):
        other=[i for i in range(n) if i!=j]
        for signs in product((0,1),repeat=n-1):
            B=[None]*n
            for i,s in zip(other,signs):B[i]=(h if s else l)[i]
            B[j]=1-sum((B[i] for i in other),Q(0))
            if l[j]<=B[j]<=h[j]:
                for mask in product((-1,1),repeat=n):
                    vals.append(dot(B,[c[i]+e*mask[i]*L[i] for i in range(n)]))
    return (min(vals),max(vals)) if vals else None

# Certified grid bracket in units u/2^m for minimal relative radius.
def bracket(A,b,bits,moveA=True,moveB=True,cap=None,m=20):
    u=p2(-bits);unit=u/Q(1<<m)
    if feasible(A,b,Q(0),moveA,moveB):return 0
    cap=(1<<(bits+m))-1 if cap is None else cap
    hi=min(1<<m,cap)
    while hi<cap and not feasible(A,b,hi*unit,moveA,moveB):hi=min(cap,2*hi)
    if not feasible(A,b,hi*unit,moveA,moveB):return None
    lo=0
    while hi-lo>1:
        k=(hi+lo)//2
        if feasible(A,b,k*unit,moveA,moveB):hi=k
        else:lo=k
    assert feasible(A,b,hi*unit,moveA,moveB) and not feasible(A,b,(hi-1)*unit,moveA,moveB)
    if moveA and moveB:witness(A,b,hi*unit)
    return hi

def joint_checks():
    C=Counter()
    for n in range(2,6):
        for z in range(18):
            # Signed rational boxes, exact or slightly perturbed consistency.
            b=[Q(((i+z*3)%7)-3,5) for i in range(n-1)]
            b.append(1-sum(b,Q(0))+Q((z%3)-1,20))
            A=[[Q(((i*11+j*7+z)%11)-5,7) for j in range(i)] for i in range(n)]
            for e in [Q(1,20),Q(1,4),Q(2,3)]:
                E=extremes(A,b,e);F=brute_extrema(A,b,e)
                assert (None if E is None else E[:2])==F
                if F is not None and F[0]<=Q(1,2)<=F[1]:witness(A,b,e);C['rationalJointWitnesses']+=1
                C['greedyVsVertices']+=1
    for bits in range(2,65):
        u=p2(-bits);lam=1+(-1)**bits*u/2;A=[[],[rne(Q(2,3),bits)]];b=[Q(1,4),Q(3,4)]
        k=bracket(A,b,bits,m=24);e0=Q(k-1,1<<24)*u;e1=Q(k,1<<24)*u
        # Isolate the closed-form root by its exact quadratic equation.
        def f(e):return lam*(1-e)*(1-e/3)-1 if lam>1 else lam*(1+e)*(1+e/3)-1
        assert (f(e0)>0 and f(e1)<=0) if lam>1 else (f(e0)<0 and f(e1)>=0)
        aonly=abs(1/lam-1);bonly=3*aonly
        assert e1<aonly<bonly
        C['RalstonClosedRoot']+=1
    return C

# Same-format constructive repairs.
def all_weighted(A,b,q,reserve=8):
    B,I=support(A,b);assert B==I
    r=(q-reserve)//2;bb=[grid(x,r) if x else Q(0) for x in b]
    bb[B[-1]]=1-sum((bb[i] for i in B[:-1]),Q(0))
    AA=[[grid(x,r) if x else Q(0) for x in row] for row in A]
    E=Q(1,2)-dot(clocks(AA),bb)
    for i in I:AA[i][active_tap(A,i)]+=E
    return AA,bb,r
def partial(A,b,q,reserve=8):
    B,I=support(A,b);assert len(I)>=2 and len(I)<len(B)
    i,j=I[:2];w=next(k for k in B if k not in I);r=(q-reserve)//3;N=2*r;M=N+r
    m=2*floorq((b[i]*p2(r))/2)+1
    bb=[grid(x,r) if x else Q(0) for x in b];bb[i]=Q(m)*p2(-r)
    step=2*abs(m);n=1+step*floorq((b[j]*p2(N)-1)/step+Q(1,2));bb[j]=Q(n)*p2(-N)
    bb[w]=1-sum((bb[k] for k in B if k!=w),Q(0))
    Bi=int(bb[i]*p2(N));Bj=int(bb[j]*p2(N));assert math.gcd(Bi,Bj)==1
    X=[row.copy() for row in A];E=Q(1,2)-dot(clocks(X),bb);X[i][active_tap(A,i)]+=E/bb[i]
    AA=[[grid(x,M) if A[h][k] else Q(0) for k,x in enumerate(row)] for h,row in enumerate(X)]
    F=(Q(1,2)-dot(clocks(AA),bb))*p2(N+M);assert F.denominator==1
    U=(int(F)*pow(Bi,-1,abs(Bj)))%abs(Bj);V=(int(F)-Bi*U)//Bj
    assert Bi*U+Bj*V==F
    AA[i][active_tap(A,i)]+=Q(U)*p2(-M);AA[j][active_tap(A,j)]+=Q(V)*p2(-M)
    return AA,bb,r
def xgcd(a,b):
    if b==0:return (abs(a),1 if a>=0 else -1,0)
    g,x,y=xgcd(b,a%b);return g,y,x-(a//b)*y
def partial_rational(A,b,q,reserve=8):
    B,I=support(A,b);i,j=I[:2];w=next(k for k in B if k not in I);r=(q-reserve)//2;N=r;M=2*r
    ratio=b[i]/b[j];p0,q0=ratio.numerator,ratio.denominator
    P=int(grid(b[i],r)*p2(r));Q1=int(grid(b[j],r)*p2(r))
    g,x,y=xgcd(q0,-p0);assert g==1
    E=1-(q0*P-p0*Q1);P+=x*E;Q1+=y*E
    assert q0*P-p0*Q1==1 and math.gcd(P,Q1)==1
    bb=[grid(z,r) if z else Q(0) for z in b];bb[i]=Q(P)*p2(-r);bb[j]=Q(Q1)*p2(-r)
    bb[w]=1-sum((bb[k] for k in B if k!=w),Q(0))
    X=[row.copy() for row in A];E=Q(1,2)-dot(clocks(X),bb);X[i][active_tap(A,i)]+=E/bb[i]
    AA=[[grid(z,M) if A[h][k] else Q(0) for k,z in enumerate(row)] for h,row in enumerate(X)]
    F=(Q(1,2)-dot(clocks(AA),bb))*p2(N+M);assert F.denominator==1
    U=(int(F)*pow(P,-1,abs(Q1)))%abs(Q1);V=(int(F)-P*U)//Q1
    assert P*U+Q1*V==F
    AA[i][active_tap(A,i)]+=Q(U)*p2(-M);AA[j][active_tap(A,j)]+=Q(V)*p2(-M)
    return AA,bb,r
def unit_row(A,b,q,reserve=8):
    B,I=support(A,b);i=I[0];r=q-reserve;bb=[grid(x,r) if x else Q(0) for x in b];bb[i]=b[i]
    other=[j for j in B if j!=i]
    if other:bb[other[-1]]=1-sum((bb[j] for j in B if j!=other[-1]),Q(0))
    AA=[[grid(x,r) if x else Q(0) for x in row] for row in A]
    AA[i][active_tap(A,i)]+=sum(A[i],Q(0))-sum(AA[i],Q(0))
    return AA,bb,r
def fast_two(A,b,q,reserve=12):
    B,I=support(A,b);assert len(B)==2 and B==I;i,j=B;c=clocks(A);r=q-reserve
    AA=[[grid(x,r) if x else Q(0) for x in row] for row in A]
    if dyadic(b[i]):
        bb=b.copy();a=max(b[i].denominator.bit_length()-1,b[j].denominator.bit_length()-1);P=int(bb[i]*p2(a));Q0=int(bb[j]*p2(a))
        F=(Q(1,2)-dot(clocks(AA),bb))*p2(a+r);g,x,y=xgcd(P,Q0)
        assert F.denominator==1 and int(F)%g==0
        AA[i][active_tap(A,i)]+=Q(x*(int(F)//g))*p2(-r);AA[j][active_tap(A,j)]+=Q(y*(int(F)//g))*p2(-r)
    else:
        diff=c[i]-c[j];assert dyadic(diff)
        extra=diff.denominator.bit_length()-1
        bb=b.copy();bb[i]=grid(b[i],r-extra);bb[j]=1-bb[i]
        D=Q(1,2)-bb[i]*diff;C=D+diff
        AA[i][active_tap(A,i)]+=C-sum(AA[i],Q(0));AA[j][active_tap(A,j)]+=D-sum(AA[j],Q(0))
    return AA,bb,r
def check_format(A,b,X,y,q,r,constant=100):
    assert moments(X,y)==(Q(1),Q(1,2))
    for a,z in zip(flat(A,b),flat(X,y)):
        assert (not a and not z) or a*z>0
        assert fits(z,q)
    assert absdist(A,b,X,y)<=constant*p2(-r)
def make(rows,b):return [[Q(x) for x in r] for r in rows],[Q(x) for x in b]

def sharp_min(q):
    # Exact nominal absolute minimum for the positive square-root witness, in original binades.
    N=1<<q;b=Q(1,3);c=Q(1,5);d=Q(13,20)
    A=[[],[c],[d]];bb=[Q(0),b,1-b]
    X,y,_=all_weighted(A,bb,q,0);best=absdist(A,bb,X,y);ans=(y[1],X[1][0],X[2][0])
    assert best<Q(1,25) # ensures every competitive point remains in the original binades
    span=range(ceilq((b-best)*N),floorq((b+best)*N)+1)
    checked=0
    for k in span:
        B=Q(k,N)
        if abs(B-b)>best:continue
        a=k;p=4*(N-k);H=2*N*N;g=math.gcd(a,p);assert H%g==0
        aa=a//g;pp=p//g;l0=((H//g)*pow(aa,-1,pp))%pp
        m0=(H-a*l0)//p;assert a*l0+p*m0==H
        C0=Q(l0,4*N)-c;D0=Q(m0,N)-d;CS=Q(pp,4*N);DS=-Q(aa,N)
        # convex max of the two absolute affine deviations; its real breakpoints are zeros or equal magnitudes.
        cand=set()
        for x,y0 in [(C0,CS),(D0,DS),(C0-D0,CS-DS),(C0+D0,CS+DS)]:
            if y0:
                t=-x/y0;k0=floorq(t);cand|={k0,k0+1}
        for t in cand:
            C=Q(l0+pp*t,4*N);D=Q(m0-aa*t,N);delta=max(abs(B-b),abs(C-c),abs(D-d))
            if delta<best:best=delta;ans=(B,C,D)
        checked+=1
    B,C,D=ans
    assert all(fits(x,q) for x in [B,1-B,C,D]) and B*C+(1-B)*D==Q(1,2)
    assert best==max(abs(B-b),abs(C-c),abs(D-d)) and best*best>=p2(-q)/480
    return {'q':q,'minAbsolute':str(best),'scaledBy2qHalf':str(best*p2(q//2)),'testedWeightIndices':checked}

def format_checks():
    cases=[
      ('all',*make([[],['1/5'],['13/20']],['0','1/3','2/3'])),
      ('all',*make([[],['1/4'],['1/2','0'],['1/3','0',str(Q(17,28)-Q(1,3))]],['0','1/5','1/3','7/15'])),
    ]
    cases += [
      ('partial',*make([[],['1/4'],['1/3',str(Q(25,28)-Q(1,3))]],['1/5','1/3','7/15'])),
      ('partial',*make([[],['1/3'],['11/15']],['1/2','-1/3','5/6'])),
      ('unit',*make([[],['0'],['1/3','5/3']],['1/6','7/12','1/4'])),
      ('fast',*make([[],['1/3'],['5/9']],['0','1/4','3/4'])),
      ('fast',*make([[],['1/4'],['7/16']],['0','-1/3','4/3']))
    ]
    C=Counter()
    for kind,A,b in cases:
        assert moments(A,b)==(Q(1),Q(1,2))
        for q in [36,48,64,96,128,192]:
            X,y,r={'all':all_weighted,'partial':partial,'unit':unit_row,'fast':fast_two}[kind](A,b,q)
            check_format(A,b,X,y,q,r);C[kind]+=1
            if kind=='partial':
                X,y,r=partial_rational(A,b,q);check_format(A,b,X,y,q,r);C['partialRational']+=1
    A,b=cases[0][1:]
    for q in range(12,129):
        X,y,r=all_weighted(A,b,q,0);check_format(A,b,X,y,q,r)
        B=y[1];c=X[1][0];d=X[2][0];L=(20*c+40*d-27*B-21)/60
        delta=absdist(A,b,X,y)
        assert L and delta*delta>=p2(-q)/480
        C['squareRootConstructed']+=1
    return dict(C),[sharp_min(q) for q in [12,14,16,18,20,24,28]]

def panel(src):
    raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()=='d0b10032ca3aebe000e7956b2b0dc9a225a3a4a8f0384bcb9b1cc09b07967924'
    tables=json.loads(gzip.decompress(raw));rows=[]
    for name,T in sorted(tables.items()):
        A=[[Q(x) for x in row] for row in T['A']];b=[Q(x) for x in T['b']]
        assert moments(A,b)==(Q(1),Q(1,2))
        fmt={}
        for bits in (11,24,53,113):
            u=p2(-bits);scale=1<<20;At=[[rne(x,bits) for x in row] for row in A];b0=[rne(x,bits) for x in b]
            undo=reldist(A,b,At,b0);cap=ceilq(undo/u*scale)
            k0=bracket(At,b0,bits,cap=cap,m=20);assert k0 is not None and k0<=cap
            kb=bracket(At,b0,bits,moveA=False,m=20)
            c,L=data(At,b0);den=sum((abs(x)*y for x,y in zip(b0,L)),Q(0))
            ka=ceilq(abs(Q(1,2)-dot(b0,c))/den/u*scale) if sum(b0,Q(0))==1 and den else None
            assert kb is None or k0<=kb
            assert ka is None or k0<=ka
            fmt[str(bits)]=[k0,kb,ka,cap]
        rows.append({'method':name,'order':T['p'],'formats':fmt})
    S={}
    for bits in (11,24,53,113):
        v=[r['formats'][str(bits)] for r in rows];w=sorted(z[0] for z in v)
        S[str(bits)]={'jointMedianUpperUnits':w[len(w)//2],'jointMaxUpperUnits':w[-1],
                       'jointZero':sum(z[0]==0 for z in v),
                       'bOnlyUnavailableAtCap':sum(z[1] is None for z in v),
                       'aOnlyConsistencyUnavailable':sum(z[2] is None for z in v),
                       'jointLessHalfUndoCertified':sum(2*z[0]<z[3]-1 for z in v),
                       'jointStrictlyLessBOnlyCertified':sum(z[1] is not None and z[0]<z[1]-1 for z in v)}
    return {'sourceSHA256':hashlib.sha256(raw).hexdigest(),'unitsPerU':1<<20,'columns':['joint','bOnly','AOnly','undoRounding'],'summary':S,'methods':rows}
def main(src):
    C=joint_checks();F,M=format_checks()
    return {'jointChecks':dict(C),'formatChecks':F,'sharpExactMinima':M,'archive':panel(src)}
