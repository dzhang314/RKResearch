"""Matched perturbation: within each of two independent fixed scalar stability polynomials.
Each block is one constructed-formula family. Do not count it as a new workload or as 16 independent designs.
"""
from local import *
from tables import table,analyze,Q
from functools import lru_cache
from collections import defaultdict,Counter
from scipy.stats import rankdata
from statistics import median,mean
U=('1/8','1/5','1/4','3/10','3/5','3/4','4/5','3/2')
def tableau(u,alpha):
    v=240*alpha/(2-5*u);c=[Q(0),2*u/3,u,v,Q(1,2),Q(1)];nodes=(0,2,3,4,5)
    b=[Q(0)]*6;A=[[Q(0)]*6 for _ in range(6)]
    for i in nodes:
        poly=[Q(1)];den=1
        for j in nodes:
            if i==j:continue
            poly=[z-c[j]*k for z,k in zip([0]+poly,poly+[0])];den*=c[i]-c[j]
        b[i]=sum(a/(k+1) for k,a in enumerate(poly))/den
    A[1][0]=c[1];A[2][1]=3*u/4;A[3][1]=3*v*v*(3*u-2*v)/(4*u*u);A[3][2]=v*v*(v-u)/(u*u)
    A[4][1]=-sum(b[i]*A[i][1]*(1-c[i]) for i in (2,3))/(b[4]*(1-c[4]));A[5][1]=-sum(b[i]*A[i][1]*c[i] for i in (2,3,4))/b[5];A[5][4]=b[4]*(1-c[4])/b[5]
    for i in (4,5):
        y=c[i]**2/2-A[i][1]*c[1]-A[i][4]*c[4];w=c[i]**3/3-A[i][1]*c[1]**2-A[i][4]*c[4]**2
        A[i][3]=(w-u*y)/(v*(v-u));A[i][2]=(y-v*A[i][3])/u
    for i in range(2,6):A[i][0]=c[i]-sum(A[i])
    return table(A,b)
@lru_cache
def fam():
    out={}
    for z in ('1/720','1/1000'):
        for u in U:
            t=tableau(Q(u),Q(z));A,b=t
            x=[Q(1)]*6;pol=[Q(1)]
            for k in range(1,7):
                pol.append(sum(a*w for a,w in zip(b,x)));x=[sum(z*v for z,v in zip(row,x)) for row in A]
            assert pol==[Q(1,math.factorial(k)) for k in range(6)]+[Q(z)]
            m={'tab':t,'p':5,'group':'matched stress','family':'same six-stage realization'};a=analyze(m)
            out[(z,u)]=(qt(t,212),a)
    return out
def probe(i):
    sp=S[i];ff=compile_model(sp);zs={};pts=json.loads((BASE/'states.json').read_text())[sp['id']];ans=[];spread=[]
    with G.context(precision=212):
        H=num(sp['h'])
        for reg in (0,1):
            t=num(pts['t'][reg]);y=tuple(num(x) for x in pts['x'][reg])
            for div in (1,2):
                h=H/div;v,delr,sub=ref(ff,t,y,h);iv=[a-b for a,b in zip(v,y)]
                for zeta in ('1/720','1/1000'):
                    inc=[];rr=[];scu=[]
                    for u in U:
                        qtab,sc=fam()[zeta,u];inc.append(fieldstep(ff,t,y,h,qtab,212));rr.append(float(dif(inc[-1],iv)));scu.append(sc)
                    var=max(dif(x,inc[0]) for x in inc)
                    same=var <= 64*(G.mpfr(2)**-195)*(1+norm(iv))
                    spread.append([reg,div,zeta,float(var),bool(same)])
                    if 'affine' in sp['tags'] and 'autonomous' in sp['tags']:assert same,(sp['id'],str(var))
                    for metric in ('treeL2','treeLinf','relativeTreeLinf','branchedL2'):
                        x=[a[metric] for a in scu]
                        val=float(np.corrcoef(rankdata(x),rankdata(rr))[0,1]) if not same and len(set(x))>1 and len(set(rr))>1 else None
                        ans.append([reg,div,zeta,metric,val])
                    if min(rr) and not same:spread[-1].append(max(rr)/min(rr))
    return sp['id'],ans,spread
if __name__=='__main__':
    out={};counts={};source={s['id']:s for s in S};fam()
    with ProcessPoolExecutor(max_workers=3) as po:
        for name,obs,sp in po.map(probe,range(len(S))):
            out[name]={'ranks':obs,'spread':sp}
    for param in ('1/720','1/1000'):
        for metric in ('treeL2','treeLinf','relativeTreeLinf','branchedL2'):
            gg=defaultdict(lambda:defaultdict(list))
            for name,v in out.items():
                if name in ('ramanless-lossy-dimer','goodwin-wage-employment'):continue
                foo=source[name];valid=[r[-1] for r in v['ranks'] if r[2]==param and r[3]==metric and r[-1] is not None]
                if valid:gg[foo.get('broad_domain',foo['domain'])][foo['subtype']].append(median(valid))
            ds={d:mean(mean(v) for v in st.values()) for d,st in gg.items()};counts[param+'/'+metric]=dict(domain_balanced_rho=mean(ds.values()),domain_rho=ds,n_domains=len(ds))
    artifact={'scores':{a+'@'+u:v[1] for (a,u),v in fam().items()},'balanced':counts,'data':out}
    with gzip.GzipFile(BASE/'matched-polynomials.json.gz','wb',mtime=0) as f:f.write(json.dumps(artifact,separators=(',',':')).encode())
    for k,v in counts.items():print(k,round(v['domain_balanced_rho'],4),v['n_domains'])
    print('identical entire family',[(id,all(r[4] for r in v['spread'])) for id,v in out.items() if any(r[4] for r in v['spread'])])
