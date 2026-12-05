#!/usr/bin/env python3
"""Exact RNE coefficient quantization and deterministic rational phase moments.
No stochastic rounding assumption, no numerical ODE solves."""
from pathlib import Path
import os,sys,math,json,gzip,argparse
from collections import Counter,defaultdict
from itertools import combinations,permutations
from functools import lru_cache
import gmpy2 as G
HERE=Path(__file__).resolve().parent
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(HERE.parent/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
from collect import INV,METHODS,ORDERS
from hierarchy import trees,fac,sym,weights
Q=G.mpq
FORMATS=tuple(range(4,114));ACTUAL=(11,24,53);MAXPERIOD=20000;CLASSCAP=32768
def p2(k):return Q(2)**k
def v2(n):return (n&-n).bit_length()-1
def binade(a):
    a=abs(Q(a));assert a
    k=int(a.numerator).bit_length()-int(a.denominator).bit_length()
    return k if p2(k)<=a else k-1
def spec(a):
    a=abs(Q(a));assert a;n=int(a.numerator);d=int(a.denominator);e=binade(a);v=v2(d)
    return n,d>>v,e,max(1,e+1+v),v
@lru_cache(None)
def order2(d):
    assert d%2==1
    if d==1:return 1
    r=2%d
    for k in range(1,MAXPERIOD+1):
        if r==1:return k
        r=2*r%d
    return None
def formatdelta(a,q):
    with G.context(precision=q,round=G.RoundToNearest):ar=Q(G.mpfr(a))
    return (ar-a)*p2(q)
def phase_delta(a,q):
    if a==0:return Q(0)
    n,d,e,start,v=spec(a);assert q>=start
    if d==1:return Q(0)
    r=n*pow(2,q-1-e-v,d)%d
    z=-r if 2*r<d else d-r
    return (1 if a>0 else -1)*Q(z,d)*p2(e+1)
def period_sequence(a,q0):
    assert a>0;n,d,e,start,v=spec(a);assert q0>=start
    P=order2(d)
    if P is None:return None
    c=p2(e+1)/d
    if d==1:return ((0,),c,1)
    r=n*pow(2,q0-1-e-v,d)%d;r0=r;seq=[]
    for _ in range(P):
        seq.append(-r if 2*r<d else d-r);r=(2*r)%d
    assert r==r0
    return tuple(seq),c,P
def grp(z,g):
    a=[0]*g
    for i,v in enumerate(z):a[i%g]+=v
    return a
def dotmoment(z,w):
    P,Q0=len(z),len(w);g=math.gcd(P,Q0);a,b=grp(z,g),grp(w,g)
    return Q(g*sum(x*y for x,y in zip(a,b)),P*Q0)
def sanity():
    for z in ((-1,3),(2,-1,0),(1,-2,5,-6),tuple(range(6))):
        for w in ((-2,1),tuple(range(3)),(2,-1,4,1,0,-2)):
            p=math.lcm(len(z),len(w));direct=Q(sum(z[i%len(z)]*w[i%len(w)]for i in range(p)),p)
            assert direct==dotmoment(z,w)
    print('CRT pairwise moment controls passed',flush=True)
def roundT(T,q):
    A,b=T
    with G.context(precision=q,round=G.RoundToNearest):
        return tuple(tuple(Q(G.mpfr(v))for v in row)for row in A),tuple(Q(G.mpfr(v))for v in b)
def delta(T,q):
    R=roundT(T,q);u=p2(-q)
    return tuple(tuple((x-y)/u for x,y in zip(a,b))for a,b in zip(R[0],T[0])),tuple((x-y)/u for x,y in zip(R[1],T[1])),R
def flat(T):return [a for row in T[0]for a in row]+list(T[1])
def combine_gradient(occ):
    # Identical magnitudes have exactly the same RNE error, up to sign.
    # Collapse *before* constructing independent/correlated phase models.
    c=defaultdict(lambda:Q(0));raw=[]
    for a,d in occ:
        if not a or not d:continue
        a=Q(a);d=Q(d);sg=1 if a>0 else -1
        if spec(a)[1]==1:continue # exact at/after the reported phase start
        c[abs(a)]+=sg*d;raw.append((a,d))
    return {a:d for a,d in c.items()if d},raw
def gradients(T):
    A,b=T;c=[sum(row,Q(0))for row in A];s=len(b)
    ac=[sum(a*x for a,x in zip(row,c))for row in A]
    ba=[sum(b[i]*A[i][j]for i in range(j+1,s))for j in range(s)]
    g1=[(a,Q(1))for a in b]
    g2=[(a,x)for a,x in zip(b,c)]+[(a,b[i])for i,row in enumerate(A)for a in row]
    g3c=[(a,x)for a,x in zip(b,ac)]+[(a,b[i]*c[j]+ba[i])for i,row in enumerate(A)for j,a in enumerate(row)]
    g3b=[(a,x*x/2)for a,x in zip(b,c)]+[(a,b[i]*c[i])for i,row in enumerate(A)for a in row]
    return {'g1':g1,'g2':g2,'g3-chain':g3c,'g3-bush':g3b}
def moments(occ,start):
    co,raw=combine_gradient(occ)
    naive0=sum((abs(d)*p2(binade(a)))**2/3 for a,d in raw)
    naive=sum((abs(d)*p2(binade(a)))**2/3 for a,d in co.items())
    bound=sum(abs(d)*p2(binade(a))for a,d in co.items())
    out={'termsBeforeSameMagnitudeMerge':len(raw),'distinctNonzeroPhaseTerms':len(co),
         'independentUniformVarianceBeforeMerge':str(naive0),'independentUniformVarianceAfterMerge':str(naive),
         'absoluteBound':str(bound)}
    seq=[];missing=[]
    for a,d in sorted(co.items()):
        z=period_sequence(a,start)
        if z is None:missing.append(str(a));continue
        zz,c,P=z;seq.append((zz,c*d,P))
    if missing:return dict(out,available=False,unknownPeriods=missing)
    if not seq:return dict(out,available=True,commonPeriod=1,mean='0',second='0',variance='0',independentMarginalSecond='0',phaseTerms=0)
    mean=Q(0);individual=Q(0);second=Q(0);indVar=Q(0)
    cached=[{}for _ in seq]
    for i,(z,c,P)in enumerate(seq):
        one=c*Q(sum(z),P);two=c*c*Q(sum(v*v for v in z),P)
        mean+=one;individual+=two;indVar+=two-one*one;second+=two
        for j,(w,d,R)in enumerate(seq[:i]):
            g=math.gcd(P,R)
            if g not in cached[i]:cached[i][g]=grp(z,g)
            if g not in cached[j]:cached[j][g]=grp(w,g)
            q=Q(g*sum(a*b for a,b in zip(cached[i][g],cached[j][g])),P*R)
            second+=2*c*d*q
    P=math.lcm(*(z[2]for z in seq));assert second>=mean*mean and second<=bound*bound
    if P<=4096:
        direct=[sum(c*z[i%r]for z,c,r in seq)for i in range(P)]
        assert mean==sum(direct)/P and second==sum(v*v for v in direct)/P
    return dict(out,available=True,commonPeriod=P,mean=str(mean),second=str(second),variance=str(second-mean*mean),
                independentMarginalSecond=str(indVar+mean*mean),sumIndividualSecond=str(individual),phaseTerms=len(seq))
def phase_gram(grad,mom,start):
    names=list(grad);result={}
    # Exact cross moments by polarizing linear-combination second moments.
    # Same individual coefficient phases are retained across tree/grade rows.
    for model,key in [('correlated','second'),('independentMarginals','independentMarginalSecond'),('independentBinadeUniform','independentUniformVarianceAfterMerge')]:
        arr=[[None]*len(names)for _ in names]
        for i,k in enumerate(names):
            if key in mom[k]:arr[i][i]=str(Q(mom[k][key]))
        result[model]=arr
    for i,k in enumerate(names):
        for j,l in enumerate(names[:i]):
            if not mom[k]['available'] or not mom[l]['available']:
                # The independent binade bound requires no known period.
                co,_=combine_gradient(grad[k]+grad[l]);v=sum((abs(d)*p2(binade(a)))**2/3 for a,d in co.items())
                arr=result['independentBinadeUniform'];x=(Q(v)-Q(arr[i][i])-Q(arr[j][j]))/2;arr[i][j]=arr[j][i]=str(x)
                continue
            m=moments(grad[k]+grad[l],start);assert m['available']
            for model,key in [('correlated','second'),('independentMarginals','independentMarginalSecond'),('independentBinadeUniform','independentUniformVarianceAfterMerge')]:
                arr=result[model];x=(Q(m[key])-Q(arr[i][i])-Q(arr[j][j]))/2
                assert x*x<=Q(arr[i][i])*Q(arr[j][j]);arr[i][j]=arr[j][i]=str(x)
    # Every available principal minor is nonnegative; all three matrices
    # are exact second-moment matrices, not covariance fits to ODE outcomes.
    for model,arr in result.items():
        for k in range(1,len(names)+1):
            for ii in combinations(range(len(names)),k):
                a=[[arr[i][j]for j in ii]for i in ii]
                if any(z is None for row in a for z in row):continue
                d=sum(((-1)**sum(p[i]>p[j] for i in range(k)for j in range(i+1,k)))*math.prod(Q(a[i][j])for i,j in enumerate(p))for p in permutations(range(k)))
                assert d>=0,(model,ii,d)
    return {'labels':names,**result}
def polyadd(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    while len(c)>1 and not c[-1]:c.pop()
    return tuple(c)
def polymul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    while len(c)>1 and not c[-1]:c.pop()
    return tuple(c)
ZERO=(Q(0),);ONE=(Q(1),)
def polyweights(T,da,db):
    A,b=T;s=len(b);Ab=[[(j,(a,v))for j,(a,v)in enumerate(zip(row,dr))if a or v]for row,dr in zip(A,da)]
    bb=[(i,(a,v))for i,(a,v)in enumerate(zip(b,db))if a or v]
    @lru_cache(None)
    def ph(t):
        if not t:return (ONE,)*s
        z=[ap(u)for u in t]
        out=[]
        for i in range(s):
            p=ONE
            for q in z:p=polymul(p,q[i])
            out.append(p)
        return tuple(out)
    @lru_cache(None)
    def ap(t):
        y=ph(t);v=[]
        for row in Ab:
            p=ZERO
            for j,a in row:p=polyadd(p,polymul(a,y[j]))
            v.append(p)
        return tuple(v)
    def W(t):
        v=ph(t);p=ZERO
        for j,a in bb:p=polyadd(p,polymul(a,v[j]))
        return p
    return W
def exact_leakage(T,q,da,db,R):
    u=p2(-q);w=polyweights(T,da,db);direct=weights(R);out={}
    for n in range(1,6):
        rows=[]
        for t in trees(n):
            z=w(t);assert len(z)<=n+1 and z[0]==Q(1,fac(t))
            co=[v/sym(t)for v in z[1:]];co +=[Q(0)]*(n-len(co))
            norm=sum(v*u**k for k,v in enumerate(co))
            assert norm==(direct(t)-z[0])/(sym(t)*u),(q,n,t)
            rows.append({'coefficients':list(map(str,co)),'normalized':str(norm),'firstPower':next((i+1 for i,v in enumerate(co)if v),None)})
        out[str(n)]=rows
    return out
def leading(T,q):
    A,b=T;c=list(map(sum,A));da,db,R=delta(T,q);dc=list(map(sum,da));u=p2(-q)
    L1=sum(db);L2=sum(x*y for x,y in zip(b,dc))+sum(x*y for x,y in zip(db,c));Q2=sum(x*y for x,y in zip(db,dc))
    X=sum(R[1])-1;Y=sum(a*sum(row)for a,row in zip(R[1],R[0]))-Q(1,2)
    assert X==u*L1 and Y==u*(L2+u*Q2)
    if q>=max(spec(a)[3] for a in flat(T)if a):
        # Sample every observed precision, not merely periodic representatives.
        assert all(v==phase_delta(a,q)for a,v in zip(flat(T),flat((da,db))))
    ar,br=R;cr=list(map(sum,ar));bc=sum(a*v*v for a,v in zip(br,cr));cc=sum(a*sum(v*x for v,x in zip(row,cr))for a,row in zip(br,ar));assert cc!=Q(1,6)
    g=1 if X else 2 if Y else 3
    z3=max(abs(cc-Q(1,6)),abs(bc-Q(1,3))/2)/u
    ans={'g':g,'Q1':str(L1),'Q2Linear':str(L2),'Q2Quadratic':str(Q2),'Q2':str(Y/u),'Q3max':str(z3)}
    if q in ACTUAL:ans['grades']=exact_leakage(T,q,da,db,R)
    return ans
def minimal_period(z):
    n=len(z)
    # Candidate periods dividing a proved common period.
    for k in range(1,n+1):
        if n%k==0 and z==z[:k]*(n//k):return k
    raise AssertionError('period')
def consistency_classification(T,start,mom):
    if not mom['available'] or mom['commonPeriod']>CLASSCAP:return None
    co,_=combine_gradient([(a,Q(1))for a in T[1]])
    P=mom['commonPeriod'];vals=[]
    seq=[(period_sequence(a,start),d)for a,d in co.items()]
    for i in range(P):
        vals.append(sum(z[0][i%z[2]]*z[1]*d for z,d in seq))
    assert Q(mom['mean'])==sum(vals,Q(0))/P and Q(mom['second'])==sum((v*v for v in vals),Q(0))/P
    pattern=''.join('0' if not v else '1' for v in vals);k=minimal_period(pattern)
    return {'start':start,'commonPeriod':P,'zeroOrNonzeroPattern':pattern[:k],
            'zeroPhaseCount':pattern.count('0'),'zeroPhaseFraction':str(Q(pattern.count('0'),P))}
def classify_closed(T,start,P):
    if P>CLASSCAP:return None
    A,b=T;c=list(map(sum,A));vals=sorted({abs(a)for a in flat(T)if a})
    D={a:period_sequence(a,start)for a in vals};assert all(v is not None for v in D.values())
    def dq(a,i):
        if not a:return Q(0)
        z,k,p=D[abs(a)];return (1 if a>0 else -1)*k*z[i%p]
    patt=[];roots=[];s1=s2=s22=Q(0);ss1=ss2=ss22=Q(0);u2only=0
    for i in range(P):
        db=[dq(a,i)for a in b];dc=[sum(dq(a,i)for a in row)for row in A]
        L1=sum(db);L2=sum(x*y for x,y in zip(b,dc))+sum(x*y for x,y in zip(db,c));Q2=sum(x*y for x,y in zip(db,dc))
        s1+=L1;s2+=L2;s22+=Q2;ss1+=L1*L1;ss2+=L2*L2;ss22+=Q2*Q2
        g=1 if L1 else 2 if L2 or Q2 else 3;patt.append(str(g))
        if not L1 and not L2 and Q2:u2only+=1
        if not L1 and L2 and Q2:
            v=-L2/Q2
            if v>0 and int(v.numerator)==1 and int(v.denominator)&(int(v.denominator)-1)==0:
                q=int(v.denominator).bit_length()-1
                if q>=start+i and (q-start-i)%P==0:roots.append(q)
    return {'start':start,'commonPeriod':P,'eventualPattern':''.join(patt[:minimal_period(''.join(patt))]),
            'countsPerCommonPeriod':dict(Counter(map(int,patt))),'isolatedGrade3Exceptions':roots,'grade2PureQuadraticPhases':u2only,
            'moments':{'L1':[str(s1/P),str(ss1/P)],'L2':[str(s2/P),str(ss2/P)],'Q2':[str(s22/P),str(ss22/P)]}}
def run_method(name,z):
    T=z['tab'];vals={abs(a)for a in flat(T)if a};start=max(4,max(spec(a)[3]for a in vals));odd={spec(a)[1]for a in vals}
    periods={str(d):order2(d)for d in sorted(odd)}
    P=math.lcm(*periods.values())if all(v is not None for v in periods.values())else None
    grad=gradients(T);mom={k:moments(v,start)for k,v in grad.items()};gram=phase_gram(grad,mom,start)
    closed=classify_closed(T,start,P)if P is not None else None;cc=consistency_classification(T,start,mom['g1'])
    if closed:
        for k,a in [('g1','L1'),('g2','L2')]:
            assert mom[k]['available'] and [mom[k]['mean'],mom[k]['second']]==closed['moments'][a]
    sweep={str(q):leading(T,q)for q in FORMATS}
    # Independent exact directional derivative replay of grade-one, grade-two,
    # and both grade-three gradient expressions from the full polynomial.
    c3=next(i for i,t in enumerate(trees(3))if fac(t)==6);b3=1-c3
    for q in ACTUAL:
        r=sweep[str(q)]['grades'];v={'g1':r['1'][0],'g2':r['2'][0],'g3-chain':r['3'][c3],'g3-bush':r['3'][b3]}
        for k,expr in grad.items():assert sum((Q(w)*formatdelta(a,q)for a,w in expr if a and w),Q(0))==Q(v[k]['coefficients'][0]),(name,q,k)
    if cc:
        pat=cc['zeroOrNonzeroPattern']
        for q in FORMATS:
            if q>=start:assert (pat[(q-start)%len(pat)]=='0')==(not Q(sweep[str(q)]['Q1']))
    if closed:
        pat=closed['eventualPattern']
        for q in FORMATS:
            if q>=start:
                g=3 if q in closed['isolatedGrade3Exceptions']else int(pat[(q-start)%len(pat)])
                assert sweep[str(q)]['g']==g
    counts=dict(Counter(v['g']for v in sweep.values()))
    out={'order':z['p'],'family':z['family'],'group':z['group'],'stages':len(T[1]),'start':start,'periodsByOddDenominator':periods,
         'commonPeriod':P,'phaseMoments':mom,'phaseGram':gram,'consistencyClasses':cc,'closedGradeClasses':closed,'sweep':sweep,'observedGrades':counts}
    print(name,'period',P,'moments',[(k,v['available'])for k,v in mom.items()],'grades',counts,'closed',None if closed is None else (len(closed['eventualPattern']),closed['countsPerCommonPeriod'],closed['grade2PureQuadraticPhases']),flush=True)
    return name,out
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--output',type=Path,default=HERE/'quantization.json.gz');pa.add_argument('--workers',type=int,default=3);op=pa.parse_args()
    from concurrent.futures import ProcessPoolExecutor
    sanity();out={}
    with ProcessPoolExecutor(max_workers=op.workers)as pool:
        for name,z in pool.map(run_method,INV,INV.values()):out[name]=z
    with gzip.GzipFile(op.output,'wb',mtime=0)as f:f.write(json.dumps({'formats':FORMATS,'actualFormats':ACTUAL,'periodCap':MAXPERIOD,'classificationCap':CLASSCAP,'treeOrder':{n:list(map(repr,trees(n)))for n in range(1,6)},'methods':out},allow_nan=False,separators=(',',':'),sort_keys=True).encode())
