#!/usr/bin/env python3
"""Frozen method inventories, exact times, long-time score coefficients."""
from pathlib import Path
from fractions import Fraction
from functools import cache
import json,math,random,sys,os
import mpmath as mp
import gmpy2 as G
BASE=Path(__file__).resolve().parent
BR=Path(os.getenv('RK_BENCHMARK',BASE.parents[1]/'rk-accuracy-benchmark-lane'))
PR=Path(os.getenv('RK_P4_RATIONAL',BASE.parent/'rk4-optima-roundoff'))
sys.path.insert(0,str(BR));from tables import load,table,trees,fac,sym
sys.path.insert(0,str(PR));from tableaux import reconstruct,RATIONAL_CLOCKS,casttable
Q=G.mpq
def methods():
    M={n:m for n,m in load().items()if m['group']=='published'}
    def add(n,tab,gr='traditional'):M[n]=dict(p=4,family=n if gr=='traditional'else 'rational-p4-optima',group=gr,tab=tab)
    add('Classical RK4',table([[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6']))
    add('Three-eighths RK4',table([[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8']))
    for n,z in RATIONAL_CLOCKS.items():add(n,casttable(reconstruct(*map(Fraction,z))),'rational-control')
    return M
@cache
def canon(t):return tuple(sorted(map(canon,t),key=repr))
@cache
def grafts(t):
    out=[canon(t+((),))]
    for i,u in enumerate(t):
        for v in grafts(u):out.append(canon(t[:i]+(v,)+t[i+1:]))
    return tuple(out)
def coefficients(tab,p):
    A,b=tab;s=len(b)
    @cache
    def phi(t):
        if not t:return (Q(1),)*s
        return tuple(math.prod(a)for a in zip(*(ap(v)for v in t)))
    @cache
    def ap(t):return tuple(sum(a*v for a,v in zip(row,phi(t)))for row in A)
    def w(t):return sum(a*v for a,v in zip(b,phi(t)))
    for k in range(1,p+1):assert all(w(t)*fac(t)==1 for t in trees(k))
    E=[]
    for k in (p+1,p+2):E.append([(w(t)-Q(1,fac(t)))/sym(t)for t in trees(k)])
    assert any(E[0])
    T=[canon(t)for t in trees(p+2)];d={t:i for i,t in enumerate(T)};M=list(E[1])
    for c,t in zip(E[0],trees(p+1)):
        for u in (canon((t,)),*grafts(canon(t))):M[d[u]]-=c/2
    R=[e*fac(t)*sym(t)for e,t in zip(E[0],trees(p+1))]
    rec=dict(order=p,relativeMax=float(max(map(abs,R))),conventionalL2=math.sqrt(float(sum(x*x for x in E[0]))),
           conventional=[list(map(str,z))for z in E],modifiedNext=list(map(str,M)))
    return rec
def decimal(q,bits):
    with G.context(precision=bits):
        return format(G.mpfr(Q(q)),'.48e')
def prepare():
    M=methods();sr={n:dict(index=j,order=m['p'],stages=len(m['tab'][1]),family=m['family'],group=m['group'],
                        A=[list(map(str,row))for row in m['tab'][0]],b=list(map(str,m['tab'][1])),
                        **{k:v for k,v in coefficients(m['tab'],m['p']).items()if k!='order'})for j,(n,m)in enumerate(M.items())}
    mp.mp.dps=110
    periods=[4*mp.pi/3,4*mp.ellipk(mp.mpf(1)/4),2*mp.pi];grids=[32,64,128]
    modes=[]
    ids=['radial-Hamiltonian','nonlinear-pendulum','Stuart-Landau']
    desc=['f=(1+I/2)Jy, I=y1^2+y2^2, y0=(1,0). Exact angular frequency 3/2.',
          'q\'=v,v\'=-sin(q); q0=0,v0=1. Energy 1/2; exact period 4K(1/4).',
          'f=(1-I)y+(2-I)Jy, y0=(1,0). Stable radius-one cycle; exact isochron phase theta-ln r with frequency 1.']
    src=[['Mathematical radial Hamiltonian calibration, H=I/2+I^2/8 with a choice of orientation'],
         ['https://doi.org/10.1093/qjmam/hbac013','https://doi.org/10.1088/0143-0807/32/2/019'],
         ['https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/abs/on-the-nonlinear-mechanics-of-wave-disturbances-in-stable-and-unstable-parallel-flows-part-1-the-basic-behaviour-in-plane-poiseuille-flow/B5A91F2ABD8B114DD10C94A9A8138CCC','https://doi.org/10.1007/s00332-024-10053-3']]
    for i in range(3):
        hs={}
        with G.context(precision=64):
            for n in grids:hs[str(n)]=str(Q(G.mpfr(mp.nstr(periods[i]/n,100))))
        modes.append(dict(id=ids[i],code=i,period=mp.nstr(periods[i],105),stepsPerPeriod=grids,
                          exactDyadicSteps=hs,cycleCheckpoints=[1,8,32,128,256],description=desc[i],sources=src[i]))
    rng=random.Random(101218);chaos=[]
    for code,name,burn,T,block,obs,h,href,base in [
      (3,'Lorenz',64,1024,128,'1/4',['1/16','1/32','1/64'],['1/128','1/256'],(1,1,20)),
      (4,'Rossler',128,2048,256,'1/2',['1/8','1/16','1/32'],['1/64','1/128'],(1,0,1))]:
        seeds=[[str(Q(c)+Q(rng.randrange(-8,9),16))for c in base]for i in range(8)]
        chaos.append(dict(id=name,code=code,burn=burn,sampleTime=T,block=block,observationInterval=obs,
            hs=h,referenceHs=href,referenceTaylorDegree=16,seeds=seeds,
            source='https://doi.org/10.1175/1520-0469%281963%29020%3C0130%3ADNF%3E2.0.CO%3B2'if code==3 else'https://doi.org/10.1016/0375-9601(76)90101-8',
            equation='x\'=10(y-x), y\'=28x-y-xz, z\'=xy-8z/3'if code==3 else"x'=-y-z,y'=x+y/5,z'=1/5+z(x-57/10)"))
    D=dict(periodic=modes,chaotic=chaos,methods=list(sr),periodicArithmetic='long double binary64 significand, selected binary128 significand replay; no FMA',
           periodicHorizon='up to 256 nominal periods; actual dyadic step times used in reference',
           primaryMethodPanel='18 published p5-p8; traditional p4 and short-rational near-optima are within-order controls',
           chaoticPrimary='means of x,y,z,x²,y²,z²,xy at common physical observation times; quadratic balance defects; whole-seed uncertainty; NEVER pointwise chaotic error after burn',
           chaoticArithmetic='direct long-double ERK; independent degree16 Taylor at two finer steps; no population-measure guarantee',
           chaoticTableaux='published p5-p8 and two traditional p4 only',
           smallDriftDiagnostic='predeclared first-order perturbative check: abs(predicted action error)<=0.01 and abs(predicted phase error)<=0.1',
           errorFloor=1e-15)
    (BASE/'design.json').write_text(json.dumps(D,indent=1,sort_keys=True)+'\n');(BASE/'methods.json').write_text(json.dumps(sr,indent=1,sort_keys=True)+'\n')
    for bits in (64,113):
        with open(BASE/f'tables-{bits}.txt','w')as f:
            f.write(str(len(M))+'\n')
            for j,(n,m)in enumerate(M.items()):
                A,b=m['tab'];k=max(i for i,q in enumerate(b)if q)+1;f.write(f'{j} {m["p"]} {k}\n')
                for row in A[:k]:
                    vals=[(j,q)for j,q in enumerate(row)if q]
                    f.write(str(len(vals))+' '+ ' '.join(f'{j} {decimal(q,bits)}'for j,q in vals)+'\n')
                vals=[(j,q)for j,q in enumerate(b)if q]
                f.write(str(len(vals))+' '+' '.join(f'{j} {decimal(q,bits)}'for j,q in vals)+'\n')
    print(len(M),'methods, exact principal and corrected next-grade residuals')
if __name__=='__main__':prepare()
