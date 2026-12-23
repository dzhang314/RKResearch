from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re, sys, json, math, hashlib
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y,k=1): return [a+k*b for a,b in zip(x,y)]
def scale(x,k): return [a*k for a in x]
def parse(src):
    for name,block in re.findall(r'ARK_BUTCHER_TABLE\(ARKODE_([A-Za-z0-9_]+),\s*\{(.*?)\n\s*\}\)',src,re.S):
        n=re.search(r'ARKodeButcherTable_Alloc\((\d+),',block)
        if not n: continue
        n=int(n[1]); A=[[Q(0) for _ in range(n)] for _ in range(n)]; b=[Q(0)]*n;c=b[:]
        try:
            for typ,i,j,expr in re.findall(r'B->(A|b|c)\[(\d+)\](?:\[(\d+)\])?\s*=\s*([^;]+);',block):
                vals=re.fullmatch(r'\s*SUN_RCONST\(([-+0-9.eE]+)\)(?:\s*/\s*SUN_RCONST\(([-+0-9.eE]+)\))?\s*',expr)
                if not vals: raise ValueError(expr)
                q=Q(vals[1])/Q(vals[2] or 1); i=int(i)
                if typ=='A': A[i][int(j)]=q
                elif typ=='b': b[i]=q
                else:c[i]=q
        except ValueError: continue
        if any(A[i][j] for i in range(n) for j in range(i+1,n)): continue
        start=int(A[0][0]==0)
        if start==n or any(A[i][i]<=0 for i in range(start,n)): continue
        # Initial explicit stage is evaluated at the exact start.
        yield name,A,b,c,start
def forms(A,b,start,mode,return_last):
    n=len(A); m=n-start; z=[Q(0)]*(2*m)
    V=[]; U=[]; E=[]; P=[]; S=[]
    for i in range(start,n):
        p=z[:]
        for j in range(start,i): p=add(p,S[j-start],A[i][j])
        v=p[:];v[i-start]+=1
        u=z[:];u[m+i-start]=1
        e=scale(add(v,u),Q(1,2))
        s=scale(add(e,v if mode=='reevaluated' else p,-1),1/A[i][i])
        V.append(v); U.append(u); E.append(e); S.append(s)
    out=E[-1] if return_last else z[:]
    if not return_last:
        for j in range(start,n):out=add(out,S[j-start],b[j])
    return V,out
def endpoint(V,out,sign):
    m=len(V);row=out[:]
    for i in reversed(range(m)):
        a=row[m+i]*sign[i];row[m+i]=0;row=add(row,V[i],a)
    return dot(row,row),row
def certify(V,out,sign,L,row):
    m=len(V);y=row[:]
    for i in range(m):y[m+i]=sign[i]*dot(V[i],y)
    l=[Q(0)]*m
    for j in reversed(range(m)):
        a=out[m+j]*dot(out,y)+sum(l[i]*V[i][m+j]*dot(V[i],y) for i in range(j+1,m))
        if y[m+j]==0:
            if a: return 'kernel-stationarity'
            # Free multiplier: a conservative fixed candidate.
            l[j]=L
        else:l[j]=a/y[m+j]
        if l[j]<0:return 'negative multiplier'
    M=[[(L if j<m else l[j-m])*(j==k)-out[j]*out[k]-sum(l[i]*V[i][j]*V[i][k] for i in range(m)) for k in range(2*m)] for j in range(2*m)]
    if any(dot(r,y) for r in M):return 'kernel-stationarity'
    for j in range(2*m):
        p=M[j][j]
        if p<0:return 'negative pivot'
        if p==0:
            if any(M[j][k] for k in range(j+1,2*m)):return 'zero pivot with cross term'
            continue
        for k in range(j+1,2*m):
            for h in range(k,2*m):
                M[k][h]-=M[k][j]*M[j][h]/p
                M[h][k]=M[k][h]
    return 'PSD'
def run(name,A,b,c,start):
    last=(b==A[-1]);m=len(A)-start;records=[]
    for mode in ('reevaluated','deduced'):
        V,out=forms(A,b,start,mode,last)
        candidates=[]
        for sign in product((-1,1),repeat=m):
            L,row=endpoint(V,out,sign)
            # For distinct clocks the scalar endpoint is approachable by smooth
            # time-dependent damping. For repeats, require consistent signs.
            compatible=all(c[start+i]!=c[start+j] or sign[i]==sign[j] for i in range(m) for j in range(i))
            candidates.append((L,sign,row,compatible))
        best=max(t[0] for t in candidates); lower=max(t[0] for t in candidates if t[3])
        status='not attempted'; signs=None
        for L,sign,row,compatible in candidates:
            if L!=best:continue
            status=certify(V,out,sign,L,row)
            if status=='PSD':signs=sign;break
        # A PSD certificate is universal; sharp only if a maximizing endpoint
        # is realizable. Keep a rational interval for the scalar lower bound.
        def sqrtencl(L):
            k=10**8;n=math.isqrt((L.numerator*k*k)//L.denominator)
            return [f'{n//k}.{n%k:08d}',f'{(n+1)//k}.{(n+1)%k:08d}']
        rec={'name':name,'mode':mode,'stages':len(A),'implicit':m,'output':'last' if last else 'weighted','endpoint_lower':sqrtencl(lower),'all_endpoint_max':sqrtencl(best),'certificate':status,'sharp':status=='PSD' and lower==best,'signs':signs}
        records.append(rec)
    return records
# Gaussian-rational unit-circle phases, determined by tan(theta/2).
# None denotes phase -1, realized as a limit of finite skew frequencies.
phase_witnesses = {
 ("ARK548L2SAb_DIRK_8_4_5","reevaluated"): [None,"513/607","549/190","1595/607","-1588/263","14989/969","0"],
 ("ARK436L2SA_DIRK_6_3_4","reevaluated"): [None,"6595/146","-295/159","713/568","0"],
 ("ARK437L2SA_DIRK_7_3_4","reevaluated"): [None,"280/221","-853/387","-559/695","-1863/905","0"],
 ("ARK437L2SA_DIRK_7_3_4","deduced"): ["0","859/887","-713/719","-747/895","-1531/870","0"],
 ("ARK548L2SA_DIRK_8_4_5","reevaluated"): [None,None,"-1363/604","-1511/982","-520/349","792/725","0"],
 ("ARK548L2SA_DIRK_8_4_5","deduced"): ["161/167","0","-29/422","-1315/941","-550/443","401/302","0"],
}
def pair_add(x,y): return x[0]+y[0],x[1]+y[1]
def pair_mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def phase_gain(V,out,phases):
    m=len(V); row=[(x,Q(0)) for x in out]
    for i in reversed(range(m)):
        t=phases[i]
        if t is None: z=(Q(-1),Q(0))
        else:
            t=Q(t);z=((1-t*t)/(1+t*t),2*t/(1+t*t))
        assert dot(z,z)==1
        a=pair_mul(row[m+i],z);row[m+i]=(Q(0),Q(0))
        row=[pair_add(r,(a[0]*v,a[1]*v)) for r,v in zip(row,V[i])]
    assert all(r==(0,0) for r in row[m:])
    return sum(dot(r,r) for r in row[:m])
if __name__=='__main__':
    data=[]
    source=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(source).hexdigest()=="9bcf4ed484441fb7b70f07719c7826706dfc45ab340d6f531717bfcdb9b0f836"
    for name,A,b,c,start in parse(source.decode()):
        records=run(name,A,b,c,start)
        for r in records:
            key=(name,r['mode'])
            if key in phase_witnesses:
                assert len(set(c[start:]))==len(A)-start
                V,out=forms(A,b,start,r['mode'],b==A[-1])
                g=phase_gain(V,out,phase_witnesses[key])
                # Strict exact separation from every scalar endpoint.
                limit=max(endpoint(V,out,sign)[0] for sign in product((-1,1),repeat=len(V)))
                assert g>limit
                k=10**8;n=math.isqrt((g.numerator*k*k)//g.denominator)
                r['vector_lower']=[f'{n//k}.{n%k:08d}',f'{(n+1)//k}.{(n+1)%k:08d}']
                r['phase_witness']=phase_witnesses[key]
            print(json.dumps(r),flush=True)
        data+=records
    assert len(data)==34
    assert sum(r['sharp'] for r in data)==24
    assert sum('vector_lower' in r for r in data)==6
    print('certified',sum(r['sharp'] for r in data),'of',len(data),file=sys.stderr)
