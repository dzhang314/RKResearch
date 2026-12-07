#!/usr/bin/env python3
"""Exact output-only RK repair classification; no trajectories."""
import sys,json,gzip,hashlib,math
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import product

def trees(p):
    out=[(1,(),1)]
    for n in range(2,p+1):
        stop=len(out);cs=[]
        def visit(rem,i):
            if rem==0:
                fac=n*math.prod(out[j][2] for j in cs)
                out.append((n,tuple(cs),fac));return
            for j in range(i,stop):
                if out[j][0]>rem:break
                cs.append(j);visit(rem-out[j][0],j);cs.pop()
        visit(n-1,0)
    return out

def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def p2(e):return Q(1<<e) if e>=0 else Q(1,1<<(-e))
def rne(x,q):
    if not x:return x
    sign=1 if x>0 else -1;a=abs(x)
    e=a.numerator.bit_length()-a.denominator.bit_length()
    while a<p2(e):e-=1
    while a>=p2(e+1):e+=1
    step=p2(e-q+1);v=a/step;n,r=divmod(v.numerator,v.denominator)
    if 2*r>v.denominator or (2*r==v.denominator and n%2):n+=1
    return sign*n*step

def profiles(A,ts):
    s=len(A);sp=[[(j,x) for j,x in enumerate(row) if x] for row in A]
    phi=[];rows=[]
    for n,cs,fac in ts:
        v=[Q(1)]*s
        for ch in cs:
            w=phi[ch]
            v=[v[i]*sum((x*w[j] for j,x in sp[i]),Q(0)) for i in range(s)]
        phi.append(v);rows.append(tuple(fac*x for x in v))
    return rows

def chain_rows(A):
    s=len(A);sp=[[(j,x) for j,x in enumerate(row) if x] for row in A]
    v=[Q(1)]*s;out=[]
    for _ in range(s):
        out.append(tuple(v));v=[sum((x*v[j] for j,x in r),Q(0)) for r in sp]
    return out

# Exact primitive-integer row elimination. Track rational coefficients only for independent rows
# and the failing row; verify each incompatibility against unscaled input rows.
def primitive(row):
    g=0
    for x in row:g=math.gcd(g,abs(x))
    if g>1:return tuple(x//g for x in row),g
    return tuple(row),1
def integers(coeff,rhs):
    a=tuple(coeff)+(rhs,);L=math.lcm(*(x.denominator for x in a))
    row,g=primitive([x.numerator*(L//x.denominator) for x in a])
    return row,Q(L,g)
def scale_combo(c,a):return {i:x*a for i,x in c.items() if x*a}
def add_combo(c,d,a):
    out=c.copy()
    for i,x in d.items():
        z=out.get(i,Q(0))+a*x
        if z:out[i]=z
        else:out.pop(i,None)
    return out

class Linear:
    def __init__(self,s):
        self.s=s;self.rows=[];self.orig=[];self.fail=None
    def clone(self):
        out=Linear(self.s);out.rows=self.rows.copy();out.orig=self.orig.copy();return out
    def add(self,a,target,key):
        assert len(a)==self.s
        idx=len(self.orig);self.orig.append((tuple(a),target,key))
        row,factor=integers(a,target);combo={idx:factor}
        for p,r,c in self.rows:
            z=row[p]
            if not z:continue
            w=r[p];g=math.gcd(abs(z),abs(w));alpha,beta=w//g,z//g
            rr=[alpha*x-beta*y for x,y in zip(row,r)]
            row,div=primitive(rr)
            combo=scale_combo(add_combo(scale_combo(combo,Q(alpha)),c,Q(-beta)),Q(1,div))
        p=next((i for i,x in enumerate(row[:-1]) if x),None)
        if p is None:
            if row[-1]:
                # Independently check a left dependency of the original coefficient rows, not
                # merely a modular rank comparison.
                for j in range(self.s):assert sum((x*self.orig[i][0][j] for i,x in combo.items()),Q(0))==0
                rhs=sum((x*self.orig[i][1] for i,x in combo.items()),Q(0))
                assert rhs==row[-1] and rhs
                self.fail={'key':key,'rankBefore':len(self.rows),'witnessSize':len(combo)}
                return False
            return True
        if row[p]<0:row=tuple(-x for x in row);combo=scale_combo(combo,Q(-1))
        self.rows.append((p,row,combo));return True
    def particular(self,free):
        b=list(free)
        for p,row,_ in self.rows[::-1]:
            b[p]=(Q(row[-1])-sum((row[j]*b[j] for j in range(self.s) if j!=p),Q(0)))/row[p]
        for a,target,_ in self.orig:assert dot(a,b)==target
        return b

def maxrepair(A,b0,ts,p,active,chain_target=None):
    order=profiles(A,ts);S=Linear(len(active))
    select=lambda row: tuple(row[j] for j in active)
    free=[b0[j] for j in active]
    if chain_target is not None:
        for k,(row,target) in enumerate(zip(chain_rows(A),chain_target),1):
            if not S.add(select(row),target,'R'+str(k)):
                return {'maxOrder':None,'failure':S.fail,'rank':None}
    good=S.clone();last=0;failure=None
    for grade in range(1,p+1):
        for i,(n,cs,fac) in enumerate(ts):
            if n!=grade:continue
            if not S.add(select(order[i]),Q(1),'t'+str(i)):
                failure=S.fail;break
        if failure:break
        last=grade;good=S.clone()
    b=good.particular(free)
    out={'maxOrder':last,'failure':failure,'rank':len(good.rows)}
    return out

def normalize(rec,bits):
    return rec

def run(src):
    raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()=='d0b10032ca3aebe000e7956b2b0dc9a225a3a4a8f0384bcb9b1cc09b07967924';D=json.loads(gzip.decompress(raw));out=[];ts=trees(max(int(t['p']) for t in D.values()))
    for name,T in sorted(D.items()):
        A=[[Q(x) for x in row] for row in T['A']];b=[Q(x) for x in T['b']];p=int(T['p']);s=len(b)
        nominal=profiles(A,ts)
        paid=0
        for k in range(1,p+1):
            if all(dot(row,b)==1 for row,t in zip(nominal,ts) if t[0]<=k):paid=k
            else:break
        if paid<p:
            out.append({'method':name,'declaredOrder':p,'nominalExactOrderThroughP':paid,'excluded':True});continue
        R=[dot(r,b) for r in chain_rows(A)];active=[j for j,x in enumerate(b) if x];allcols=list(range(s));formats={}
        for bits in (11,24,53,113):
            At=[[rne(x,bits) for x in row] for row in A];b0=[rne(x,bits) for x in b]
            rows=profiles(At,ts);actual=0
            for k in range(1,p+1):
                if all(dot(r,b0)==1 for r,t in zip(rows,ts) if t[0]<=k):actual=k
                else:break
            modes={}
            for key,cols,R0 in [('unrestricted',allcols,None),('support',active,None),('unrestrictedR',allcols,R),('supportR',active,R)]:
                modes[key]=normalize(maxrepair(At,b0,ts,p,cols,R0),bits)
            assert modes['unrestricted']['maxOrder']>=modes['support']['maxOrder']>=actual
            for k in ['unrestricted','support']:
                x=modes[k+'R']['maxOrder']
                if x is not None:assert x<=modes[k]['maxOrder']
            formats[str(bits)]={'roundedExactOrderThroughP':actual,'AExact':At==A,**modes}
        out.append({'method':name,'order':p,'stages':s,'activeWeights':len(active),'group':T.get('group'),'formats':formats})
        print('checked '+name,file=sys.stderr,flush=True)
    valid=[r for r in out if not r.get('excluded')];summary={}
    for bits in (11,24,53,113):
        s={}
        for mode in ['unrestricted','support','unrestrictedR','supportR']:
            m=[r['formats'][str(bits)][mode]['maxOrder'] for r in valid]
            s[mode]={'fullOrder':sum(x==r['order'] for x,r in zip(m,valid)), 'maxOrderHistogram':dict(sorted(Counter(str(x) for x in m).items())),
                       'Rinfeasible':sum(x is None for x in m)}
        s['AExact']=sum(r['formats'][str(bits)]['AExact'] for r in valid)
        s['roundedFull']=sum(r['formats'][str(bits)]['roundedExactOrderThroughP']==r['order'] for r in valid)
        summary[str(bits)]=s
    return {'sourceSHA256':hashlib.sha256(raw).hexdigest(),'included':len(valid),'excluded':len(out)-len(valid),'summary':summary,'methods':out}


def mv(A,v):return [dot(r,v[:len(r)]) for r in A]
def powv(v,k):return [x**k for x in v]
def had(a,b):return [x*y for x,y in zip(a,b)]
def modulus_period(x):
    d=x.denominator
    while d%2==0:d//=2
    if d==1:return 1
    k=1;r=2%d
    while r!=1:k+=1;r=(2*r)%d
    return k
def solve_rows(rows,targets,free):
    S=Linear(len(free))
    for i,(a,b) in enumerate(zip(rows,targets)):assert S.add(a,b,str(i))
    return S.particular(free),len(S.rows)
def dual_unique(rows,target,b0):
    b,n=solve_rows(rows,target,b0);assert n==len(b0)==len(rows)
    v=[(x-y)/y for x,y in zip(b,b0)];j=max(range(len(v)),key=lambda i:abs(v[i]))
    N=[[x*y for x,y in zip(r,b0)] for r in rows]
    rhs=[Q(0)]*len(v);rhs[j]=Q(1 if v[j]>=0 else -1)
    lam,k=solve_rows(list(zip(*N)),rhs,[Q(0)]*len(v));assert k==len(v)
    assert sum(abs(dot(col,lam)) for col in zip(*N))==1
    res=[y-dot(a,b0) for a,y in zip(rows,target)]
    assert dot(lam,res)==abs(v[j])
    return abs(v[j])

def theorem_checks():
    counts=Counter();ts4=trees(4);ts3=trees(3)
    classical=[[],[Q(1,2)],[Q(0),Q(1,2)],[Q(0),Q(0),Q(1)]]
    bc=[Q(1,6),Q(1,3),Q(1,3),Q(1,6)]
    b38=[Q(1,8),Q(3,8),Q(3,8),Q(1,8)]
    for bits in range(2,129):
        u=p2(-bits);lam=1+(-1)**bits*u/2;t=rne(Q(1,3),bits);assert t-Q(1,3)==(-1)**bits*u/6
        assert [rne(x,bits) for x in bc]==[lam*x for x in bc]
        assert all(dot(r,bc)==1 for r in profiles(classical,ts4))
        if bits<=24:
            C=chain_rows(classical)
            y=[Q(1,math.factorial(k)) for k in range(1,5)]
            assert dual_unique(C,y,[rne(x,bits) for x in bc])==abs(1/lam-1)
            counts['dualOptimalCertificates']+=1
        A=[[],[t],[-t,Q(1)],[Q(1),Q(-1),Q(1)]]
        c=mv(A,[Q(1)]*4);ac=mv(A,c);d=1-2*t;v=1/(12*t*(1-t));w=Q(1,2)-v
        K=(1-t)*(4*t-1);L=t*(1-t)*d;D=(3*t-1)*d*d/(12*t*(1-t));z=-D/K
        b=[w+d*z,v-z,v+z,w-d*z]
        assert all(dot(r,b)==1 for r in profiles(A,ts3))
        Q0=8*t*t-7*t+1;P=8*t**3-4*t*t-3*t+1
        rows=[powv(c,3),had(c,ac),mv(A,powv(c,2)),mv(A,ac)]
        residual=[fac*dot(r,b)-1 for fac,r in zip([4,8,12,24],rows)]
        want=[(3*t-1)*d**3/(3*(1-t)*(4*t-1)),
              (3*t-1)*P/(3*(1-t)**2*(4*t-1)),
              (3*t-1)*d*d/((1-t)*(4*t-1)),
              -(3*t-1)*Q0/((1-t)**2*(4*t-1))]
        assert residual==want and abs(residual[-1])>max(abs(x) for x in residual[:-1])
        B4=1/(24*t);B3=(6*t-1)/(24*t*t);B2=(Q(1,2)-(1-t)*B3-B4)/t;B1=1-B2-B3-B4
        br=[B1,B2,B3,B4];assert [dot(r,br) for r in chain_rows(A)]==[Q(1,math.factorial(k)) for k in range(1,5)]
        assert 3*dot(powv(c,2),br)-1==(3*t-1)*Q0/(8*t*t)!=0
        z0=-6*D/(6*K+4*L);B=[w+d*z0,v-z0,v+z0,w-d*z0]
        assert dot(ac,B)-Q(1,6)==D+K*z0 and dot(powv(c,3),B)-Q(1,4)==-L*z0
        assert 6*abs(D+K*z0)==4*L*abs(z0)==24*L*abs(D)/(6*K+4*L)
        # Exact rank proof and LP optimum from the unique full order-three system.
        if bits<=32:
            rr=profiles(A,ts3);assert len(rr)==4
            bb,n=solve_rows(rr,[Q(1)]*4,b38);assert n==4 and bb==b
            assert dual_unique(rr,[Q(1)]*4,b38)==max(abs((x-y)/y) for x,y in zip(b,b38))
            assert maxrepair(A,b38,ts4,4,list(range(4)))['maxOrder']==3
            counts['dualOptimalCertificates']+=1
        counts['threeEighthsFormats']+=1
    # O(1) repair witness.
    A=[[],[Q(1,2)],[Q(-1),Q(2)],[Q(-2,3),Q(4,3),Q(1,3)]]
    b=[Q(1,6),Q(2,3),Q(1,12),Q(1,12)]
    assert all(dot(r,b)==1 for r in profiles(A,ts3))
    assert dot(chain_rows(A)[3],b)==Q(1,36)
    for bits in range(2,65):
        u=p2(-bits);lam=1+(-1)**bits*u/2;At=[[rne(x,bits) for x in r] for r in A]
        assert At[:3]==A[:3] and At[3]==[lam*x for x in A[3]]
        r=profiles(At,ts3);b0=[rne(x,bits) for x in b]
        assert b0==[lam*x for x in b]
        bb,n=solve_rows(r,[Q(1)]*4,b0);assert n==4 and bb==[Q(1,6),Q(2,3),Q(1,6),Q(0)]
        mu=max(abs((x-y)/y) for x,y in zip(bb,b0));assert mu==max(Q(1),abs(2/lam-1),abs(1/lam-1))
        if bits<=12:assert dual_unique(r,[Q(1)]*4,b0)==mu;counts['dualOptimalCertificates']+=1
        counts['nonvanishingFormats']+=1
    # Divergent positive-clock witness, all exact phase identities.
    A=[[],[Q(3,13)],[Q(-4125,6137),Q(8970,6137)],[Q(175853,92055),Q(-40274,18411),Q(16,15)]]
    b=[Q(4,135),Q(1183,2484),Q(6137,24840),Q(6137,24840)]
    assert all(x>0 for x in b) and all(dot(r,b)==1 for r in profiles(A,ts3))
    assert dot(chain_rows(A)[3],b)*24==Q(32,15)
    L=math.lcm(*(modulus_period(x) for r in A for x in r));assert L==1368
    u=p2(-24);D=[[(rne(x,24)-x)/u for x in r] for r in A]
    assert D==[[],[Q(1,52)],[Q(-176,6137),Q(-3054,6137)],[Q(-46568,92055),Q(-17560,18411),Q(14,15)]]
    a=A[1][0];c=sum(A[2]);x=A[2][1];y=A[3][1];z=A[3][2]
    da=D[1][0];dc=sum(D[2]);dx=D[2][1];dy=D[3][1];dz=D[3][2]
    assert c==sum(A[3])==Q(15,19) and dc==sum(D[3])==-Q(10,19)
    assert a*(x-y)-c*z==0 and da*(x-y)+a*(dx-dy)-dc*z-c*dz==0 and da*(dx-dy)-dc*dz==Q(1,2)
    logder=da/a+dx/x-3*da/(2-3*a)-dc/c-(dc-da)/(c-a)
    assert logder==Q(818483,609960)
    for bits in [24,24+L,24+2*L,24+3*L]:
        u=p2(-bits);At=[[rne(x,bits) for x in r] for r in A]
        assert At==[[x+u*z for x,z in zip(r,d)] for r,d in zip(A,D)]
        c0=mv(At,[Q(1)]*4);ac=mv(At,c0);assert c0[2]==c0[3] and ac[2]-ac[3]==u*u/2 and all(0<=v<=1 for v in c0)
        W=(2-3*c0[1])/(6*c0[2]*(c0[2]-c0[1]));B4=(W*ac[2]-Q(1,6))/(u*u/2)
        r=profiles(At,ts3);bb,n=solve_rows(r,[Q(1)]*4,b)
        assert n==4 and bb[3]==B4 and bb[2]==W-B4<0 and B4>0
        assert abs(u*B4-Q(818483,1829880))<Q(1,1000000)
        counts['divergentFormats']+=1
    # Triangular-grid feature construction on a shared-origin Euler branch layout.
    for p in range(2,9):
        ts=trees(p)
        for variant in ['nominal','q11','q24','q53','negative']:
            alpha=[None]+[(Q(1,m) if variant=='nominal' else -Q(1,m) if variant=='negative' else rne(Q(1,m),int(variant[1:]))) for m in range(1,p+1)]
            assert len(set(alpha[1:]))==p and all(alpha[1:])
            A=[[]];nodes=[(Q(0),Q(0))];branch=[]
            for m in range(2,p+1):
                ii=[]
                for k in range(1,m):
                    i=len(A);row=[Q(0)]*i;row[0]=alpha[m]
                    for j in ii:row[j]=alpha[m]
                    A.append(row);nodes.append((alpha[m],k*alpha[m]));ii.append(i)
                branch.append((m,ii))
            s=len(A);features=[tuple([Q(1)]*s)];target=[Q(1)]
            for g in range(1,p):
                for j in range(1,g+1):
                    i=g-j;features.append(tuple(a**i*c**j for a,c in nodes));target.append(Q(1,j+1) if i==0 else Q(0))
            b,n=solve_rows(features,target,[Q(0)]*s);assert n==s
            for r in profiles(A,ts):assert dot(r,b)==1;counts['EulerTreeChecks']+=1
            for k,r in enumerate(chain_rows(A),1):assert dot(r,b)==(Q(1,math.factorial(k)) if k<=p else Q(0))
            if variant=='nominal':
                lam=[None]+[math.prod((-alpha[j])/(alpha[m]-alpha[j]) for j in range(1,p+1) if j!=m) for m in range(1,p+1)]
                want=[sum(lam[m]/m for m in range(1,p+1))]
                for m,ii in branch:want.extend([lam[m]/m]*len(ii))
                assert b==want;counts['EulerNominalWeights']+=len(b)
            counts['EulerFeatureSystems']+=1
    return dict(sorted(counts.items()))

if __name__=='__main__':
    src=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'erk-accuracy-geometric-continuum-holdout'/'tableaux.json.gz')
    result=run(src)
    result['theorems']=theorem_checks()
    # Retain a compact readable ledger and a digest of the complete exact classification.
    # All left-null and particular-solution checks are performed before compression.
    digest=hashlib.sha256(json.dumps(result,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
    compact={k:v for k,v in result.items() if k!='methods'}
    compact['completeLedgerSHA256']=digest
    modes=('unrestricted','support','unrestrictedR','supportR')
    compact['formatColumns']=['roundedOrder','AExact',*modes]
    counts=Counter();small=[]
    for r in result['methods']:
        if r.get('excluded'):small.append(r);continue
        z={k:v for k,v in r.items() if k!='formats'};z['formats']={}
        for q,f in r['formats'].items():
            z['formats'][q]=[f['roundedExactOrderThroughP'],f['AExact']]+[f[m]['maxOrder'] for m in modes]
            for m in modes:
                counts['exactLeftRelations']+=int(f[m]['failure'] is not None)
                counts['exactParticularSolutions']+=int(f[m]['maxOrder'] is not None)
                counts['systems']+=1
        small.append(z)
    compact['certificateCounts']=dict(sorted(counts.items()))
    compact['methods']=small
    print(json.dumps(compact,sort_keys=True,separators=(',',':'),allow_nan=False))
