"""Local principal truncation benchmark on intact DETEST nonstiff A and B blocks.
The benchmark selection, initial states and equations come from the NS IVALU/FCN
of https://www.netlib.org/toms/648.gz; not the stiff tests of the same name.
Reimplemented from the equations; no external solver, reference trajectories or
code are copied. For each method, both series are computed over rationals.
Requires gmpy2, NumPy/SciPy and the sibling higher-order tableau fixture.
"""
import argparse,json,math,sys,itertools
from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
import numpy as np
import gmpy2 as g
from scipy.stats import spearmanr
Q=g.mpq
P=argparse.ArgumentParser()
P.add_argument('--tables-dir',type=Path,default=Path(__file__).resolve().parent.parent/'erk-accuracy-measures-high-order-trajectory')
P.add_argument('--output',type=Path)
args=P.parse_args();sys.path.insert(0,str(args.tables_dir))
import tables as T
M=T.load()
S=json.loads((args.tables_dir/'scores.json').read_text())
# Dense polynomials in h modulo h^(n+1), ordinary Taylor coefficients.
class J:
    n=9
    def __init__(self,a=0):
        if isinstance(a,J):self.v=a.v
        else:
            l=list(a) if isinstance(a,(list,tuple)) else [a]
            self.v=tuple(Q(q) for q in (l+[0]*J.n)[:J.n+1])
    def __add__(self,y):
        if not isinstance(y,J):return J((self.v[0]+y,)+self.v[1:])
        return J([a+b for a,b in zip(self.v,y.v)])
    __radd__=__add__
    def __neg__(self):return J([-a for a in self.v])
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        if not isinstance(y,J):return J([q*y for q in self.v])
        a,b=self.v,y.v;return J([sum(a[i]*b[k-i] for i in range(k+1)) for k in range(J.n+1)])
    __rmul__=__mul__
    def __truediv__(self,y):
        if not isinstance(y,J):return J([q/y for q in self.v])
        v=[];b=y.v
        for k in range(J.n+1):v.append((self.v[k]-sum(b[i]*v[k-i] for i in range(1,k+1)))/b[0])
        return J(v)
    def sqrt(self):
        r,exact=g.isqrt_rem(self.v[0].numerator);s,exact2=g.isqrt_rem(self.v[0].denominator)
        assert not exact and not exact2
        v=[Q(r,s)]
        for k in range(1,J.n+1):v.append((self.v[k]-sum(v[i]*v[k-i] for i in range(1,k)))/(2*v[0]))
        return J(v)
    def cos(self):
        # Used only for t=c*h or t=h. Avoid representing transcendental constants.
        assert self.v[0]==0 and not any(self.v[2:]);c=self.v[1]
        return J([Q((-1)**(k//2),math.factorial(k))*c**k if k%2==0 else Q(0) for k in range(J.n+1)])
    def shift(self,x=0):return J([x,*self.v[:-1]])
def sqrt(x):return x.sqrt() if isinstance(x,J) else g.sqrt(x)
def cos(x):return x.cos() if isinstance(x,J) else g.cos(x)
initial={'A1':(1,),'A2':(1,),'A3':(1,),'A4':(1,),'A5':(4,),
         'B1':(1,3),'B2':(2,0,1),'B3':(1,0,0),'B4':(3,0,0),'B5':(0,1,1)}
def rhs(n,t,y):
    x=y[0]
    if n=='A1':return (-x,)
    if n=='A2':return (-x*x*x/2,)
    if n=='A3':return (cos(t)*x,)
    if n=='A4':return ((1-x/20)*x/4,)
    if n=='A5':return ((x-t)/(x+t),)
    a,b=y[:2]
    if n=='B1':return (2*a*(1-b),b*(a-1))
    c=y[2]
    if n=='B2':return (b-a,a-2*b+c,b-c)
    if n=='B3':return (-a,a-b*b,b*b)
    if n=='B4':
        rad=sqrt(a*a+b*b)
        # Original FCN: the denominators do NOT divide the unscaled rotation.
        return (-b-a*c/rad,a-b*c/rad,a/rad)
    if n=='B5':return (b*c,-a*c,-Q(51,100)*a*b)
    raise ValueError(n)
def exactjet(n,degree):
    # Insert y(h)=sum_j y_j h^j into y'=f(t,y); no RK formulas used.
    J.n=degree
    y=[J(q) for q in initial[n]];t=J([0,1])
    for d in range(1,degree+1):
        f=rhs(n,t,y)
        y=[J((*v.v[:d],u.v[d-1]/d)) for v,u in zip(y,f)]
    return [v.v for v in y]
def rkj(n,tab,degree):
    J.n=degree;A,b=tab;d=len(initial[n]);K=[];h=J([0,1])
    for row in A:
        y=[sum((a*K[j][k] for j,a in enumerate(row) if a),J()).shift(x) for k,x in enumerate(initial[n])]
        K.append(rhs(n,h*sum(row),y))
    return [sum((a*K[j][k] for j,a in enumerate(b) if a),J()).shift(x).v for k,x in enumerate(initial[n])]
def rkf(n,tab,h):
    A,b=tab;d=len(initial[n]);K=[]
    for row in A:
        y=[g.mpfr(x)+h*sum((g.mpfr(a)*K[j][k] for j,a in enumerate(row) if a),g.mpfr(0)) for k,x in enumerate(initial[n])]
        K.append(rhs(n,h*g.mpfr(sum(row)),y))
    return [g.mpfr(x)+h*sum((g.mpfr(a)*K[j][k] for j,a in enumerate(b) if a),g.mpfr(0)) for k,x in enumerate(initial[n])]
def horner(a,h):
    s=g.mpfr(0)
    for x in a[::-1]:s=g.mpfr(x)+h*s
    return s
def norm(v):return g.sqrt(sum(q*q for q in v))
def algebra():
    results={}
    for n in initial:
        truth=exactjet(n,32);rows={}; y0=g.mpfr(initial[n][0])
        for m,info in M.items():
            p=info['p'];table=info['tab'];y=rkj(n,table,p+1)
            assert all(u[:p+1]==v[:p+1] for u,v in zip(truth,y)),(n,m)
            defects=[v[p+1]-u[p+1] for u,v in zip(truth,y)]
            sq=sum(d*d for d in defects);rec={'principalSq':str(sq)}
            for k in (5,7,9):
                with g.context(precision=320):
                    h=g.mpfr(2)**-k
                    ref=[horner(u,h) for u in truth]
                    low=[horner(u[:25],h) for u in truth]
                    out=rkf(n,table,h)
                    err=norm([a-b for a,b in zip(out,ref)])
                    unc=norm([a-b for a,b in zip(ref,low)])
                    # truncation of the local reference is checked against the
                    # actual absolute error, including a superconvergent case.
                    assert unc < err*g.mpfr('1e-14') or unc==0,(n,m,k,unc,err)
                    rec['h'+str(k)]=float(err/h**(p+1))
            rows[m]=rec
        results[n]=rows
    return results
def extra_scores(M):
    sc={}
    for m,inf in M.items():
        A,b=inf['tab'];p=inf['p'];nz=[[(j,x) for j,x in enumerate(r) if x] for r in A];n=len(b)
        @cache
        def phi(t):
            return tuple(math.prod(rr) for rr in zip(*(ap(u) for u in t))) if t else (Q(1),)*n
        @cache
        def ap(t):
            v=phi(t);return tuple(sum((w*v[j] for j,w in row),Q(0)) for row in nz)
        @cache
        def wt(t):return sum(w*v for w,v in zip(b,phi(t)))
        ch=()
        for _ in range(p):ch=(ch,)
        rel={t:T.fac(t)*wt(t)-1 for t in T.trees(p+1)}
        rr={t:(wt(t)-Q(1,T.fac(t)))/T.sym(t) for t in rel}
        def deg(t):return max([len(t),*(deg(u) for u in t)])
        s={'chain':abs(rel[ch]),'all':max(map(abs,rel.values())),'branched':max(abs(u) for t,u in rel.items() if t!=ch),
           'degree2':max(abs(u) for t,u in rel.items() if deg(t)<=2),'degree3':max(abs(u) for t,u in rel.items() if deg(t)<=3)}
        # Squared principal norm is rational; for ratios return the norm itself.
        s['treeL2']=math.sqrt(float(sum(d*d for d in rr.values())))
        assert math.isclose(float(s['all']),S[m]['relativeTreeLinf'],rel_tol=1e-13)
        sc[m]={k:float(v) for k,v in s.items()}
    return sc
field={'A1':'chain','A2':'degree3','A3':'all','A4':'degree2','A5':'all','B1':'degree2','B2':'chain','B3':'degree2','B4':'all','B5':'degree2'}
def summary(results,scores):
    rec={}; tiny=1e-90
    subsets={
      'all':list(M),
      'published':[m for m,v in M.items() if v['group']=='published'],
      'no-previous-family':[m for m,v in M.items() if v['family'] not in ('Fehlberg 45','Cash-Karp','Dormand-Prince 54','Euler extrapolation','Bogacki-Shampine','step-doubling RK4')],
    }
    for subset,ms in subsets.items():
      for p in range(5,9):
        sel=[m for m in ms if M[m]['p']==p]
        if len(set(M[m]['family'] for m in sel))<2:continue
        for meas in ('principalSq','h5','h7','h9'):
          for f in ('chain','all','branched','treeL2','adaptive','visible'):
            key='/'.join(map(str,[subset,p,meas,f]));DD=[]
            for n,rr in results.items():
                vals={m:(Q(rr[m][meas]) if meas=='principalSq' else float(f'{rr[m][meas]:.10g}')) for m in sel}
                col=f if f not in ('adaptive','visible') else ((field[n] if f=='visible' else ('chain' if field[n]=='chain' else 'all')))
                for m,l in itertools.combinations(sel,2):
                    a,b=vals[m],vals[l];u,v=(scores[s][col] for s in (m,l));ff=tuple(sorted((M[m]['family'],M[l]['family'])))
                    if ff[0]==ff[1] or a==b:continue
                    ys=(a>b)-(a<b);xs=(u>v)-(u<v)
                    log=None
                    if u>0 and v>0 and a>0 and b>0:
                        target=math.log10(float(a)/float(b))*(.5 if meas=='principalSq' else 1)
                        log=abs(target-math.log10(u/v))
                    DD.append((n,ff,(1+ys*xs)/2,log))
            def meanD(data,ix=2):
                d=defaultdict(list)
                for row in data:
                    if row[ix] is not None:d[row[0],row[1]].append(row[ix])
                e=defaultdict(list)
                for (n,fm),v in d.items():e[n].append(np.mean(v))
                return {n:float(np.mean(vv)) for n,vv in e.items()}
            obs=meanD(DD);logs=meanD(DD,3)
            def avg(v):return float(np.mean(v)) if len(v) else None
            def equal_blocks(d):
                vs=[avg([v for k,v in d.items() if k.startswith(letter)]) for letter in 'AB']
                return avg([v for v in vs if v is not None])
            flags=sorted(set(M[m]['family'] for m in sel))
            loc={x:equal_blocks(meanD([r for r in DD if x not in r[1]])) for x in flags}
            loo=[v for v in loc.values() if v is not None]
            rec[key]={'nMethods':len(sel),'nFamilies':len(flags),'perODE':obs,'balanced':equal_blocks(obs),'logs':equal_blocks(logs),
              'affine':avg([v for n,v in obs.items() if field[n]=='chain']),'nonaffine':avg([v for n,v in obs.items() if field[n]!='chain']),
              'withoutA3':equal_blocks({n:v for n,v in obs.items() if n!='A3'}),'dropFamilyRange':[min(loo),max(loo)] if loo else None}
    return rec
if __name__=='__main__':
    vals=algebra(); sc=extra_scores(M); outs=summary(vals,sc)
    data={'fixture':{m:{'order':M[m]['p'],'family':M[m]['family'],'group':M[m]['group']} for m in M},
          'scores':sc,'cases':initial,'visibility':field,'rows':vals,'analysis':outs}
    z=json.dumps(data,allow_nan=False,separators=(',',':'))
    if args.output:args.output.write_text(z+'\n')
    else:print(z)
