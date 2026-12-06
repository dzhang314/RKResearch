#!/usr/bin/env python3
"""Paired error/profile/work analysis; no fitted cost or method weights."""
from split_holdout import *
from statistics import median
from itertools import combinations
from profile import histogram
from split_profiles import weight_sum
from math import sqrt

C=gzread(HERE/'split-cells.json.gz')
assert len(C)==37 and sum(len(c['rows'])for c in C)==7400
assert all(not r['guard']and r['actualResolved']and r['predictionResolved']for c in C for r in c['rows'])
old={r['id']:r for r in REF};P=gzread(SP/'split-profiles.json.gz')
from profile import HERE as PROF
profiles={(x['p'],x['variant']):x for x in gzread(PROF/'profiles.json.gz')}
splits={(r['p'],r['q']):r for r in P}
scores={}
for p in ORDERS:
    scores[p]={}
    for q in range(p//2,p):
        x=splits[p,q];scores[p][f'head-{q}']={k:v['value']for k,v in x['norms'].items()}
    for mode in ('original','centered'):
        x=profiles[p,mode]
        scores[p][mode]={'relativeL1':x['relative']['L1'],'relativeL2':x['relative']['L2'],
                    'conventionalL1':x['conventional']['L1'],'conventionalL2':x['conventional']['L2']}
    rr=(p-2)//2;E=terminal_fast(p,(Q(rr+1,p+1),Q(1,2)));H=histogram(p,E)
    N=sum(v[0]for v in H.values());W=sum(v[1]for v in H.values());W2=sum(v[2]for v in H.values())
    scores[p]['half-d']={'relativeL1':float(sum(abs(k)*v[0]for k,v in H.items())/N),
        'relativeL2':sqrt(float(sum(k*k*v[0]for k,v in H.items())/N)),
        'conventionalL1':float(sum(abs(k)*v[1]for k,v in H.items())/W),
        'conventionalL2':sqrt(float(sum(k*k*v[2]for k,v in H.items())/W2))}
    scores[p]['taylor']={k:1. for k in scores[p]['half-d']}
groups={}
affine=[]
for c in C:
    # Existing method calculations are loaded by reference, not republished.
    R=c['rows']+[r for r in old[c['id']]['rows']if r['p']in ORDERS and ((r['div']==2)or(r['div']==512 and r['bits']==576))]
    g={}
    for r in R:
        k=(r['state'],r['p'],r['div'],r['bits']);m=r['mode'];assert m not in g.setdefault(k,{})
        e=dict(r,work=c['work'][str(r['p'])][m]);g[k][m]=e
    for k,v in g.items():
        assert set(v)==set((*modes(k[1]),'original','centered','taylor'))
        if c['affineControl']and k[-1]==576:
            affine.append(max(x['error']for x in v.values())-min(x['error']for x in v.values()))
        if not c['affineControl']:groups[(c['id'],*k)]=v
assert all(x==0 for x in affine)
def desc(v):return dict(n=len(v),min=min(v),median=median(v),max=max(v))
def diff(g,a,b):
    z=[d[a]['error']-d[b]['error']for d in g];return dict(desc(z),wins=sum(x>0 for x in z),ties=sum(x==0 for x in z))
def sign(a,b):return (a>b)-(a<b)
def ranking(g,onlySplits):
    S={k:collections.Counter()for k in ('signed','relativeL1','relativeL2','conventionalL1','conventionalL2')}
    ties=0
    for d in g:
        p=next(iter(d.values()))['p'];ms=[m for m in d if not onlySplits or m.startswith('head-')]
        for a,b in combinations(ms,2):
            z=sign(d[a]['error'],d[b]['error'])
            if not z:ties+=1;continue
            for k in S:
                z0=sign(d[a]['predicted'],d[b]['predicted'])if k=='signed'else sign(scores[p][a][k],scores[p][b][k])
                S[k]['correct'if z0==z else 'wrong'if z0 else 'tie']+=1
    return dict(ties=ties,scores={k:dict(v)for k,v in S.items()})
def dom(a,b):
    x=(a['error'],*a['work']);y=(b['error'],*b['work'])
    return all(i<=j for i,j in zip(x,y)) and any(i<j for i,j in zip(x,y))
def winners(g,p):
    only=collections.Counter();allm=collections.Counter();front=collections.Counter();regret=[]
    balanced=f'head-{p//2}';hs=[m for m in modes(p)if m.startswith('head-')]
    for v in g:
        mn=min(v[m]['error']for m in hs);mo=min(r['error']for r in v.values())
        for m in hs:
            if v[m]['error']==mn:only[m]+=1
        for m,r in v.items():
            if r['error']==mo:allm[m]+=1
            if not any(dom(a,r)for a in v.values()if a is not r):front[m]+=1
        regret.append(v[balanced]['error']-mn)
    return dict(bestSplit=dict(only),bestAll=dict(allm),front=dict(front),balancedRegretBits=desc(regret))
Sout=dict(counts=dict(models=37,nonControlModels=34,newRows=7400,affineHighTieGroups=len(affine),nonControlGroups=len(groups)),
          scorecard=scores,comparison={},rank={},work={})
for p in ORDERS:
    balanced=f'head-{p//2}';long=f'head-{p-1}'
    for bits,div in ((576,2),(576,512),(113,2),(53,2)):
        g=[v for k,v in groups.items()if k[2:]==(p,div,bits)];assert len(g)==68
        new=[r for v in g for m,r in v.items()if (m.startswith('head-')or m=='half-d')]
        key=f'p{p} q{bits} div{div}'
        Sout['comparison'][key]=dict(winners(g,p),
           signedDiscrepancy=desc([r['vectorDiscrepancy']for r in new]),within1percent=sum(r['vectorDiscrepancy']<.01 for r in new),
           pair={f'{a}->{b}':diff(g,a,b)for a,b in (('taylor',balanced),('original',balanced),('centered',balanced),
               ('centered','half-d'),(balanced,'half-d'),(balanced,long),('taylor','half-d'))})
        Sout['rank'][key]=dict(all=ranking(g,False),splits=ranking(g,True))
    z=[c['work'][str(p)]for c in C]
    work0={m:dict(scalarRatio=desc([u[m][0]/u['taylor'][0]for u in z]),
         primitiveRatio=desc([u[m][1]/u['taylor'][1]for u in z if u['taylor'][1]]))
           for m in z[0]}
    work0['balancedMinScalarCount']=sum(u[balanced][0]==min(u[m][0]for m in u if m.startswith('head-'))for u in z)
    Sout['work'][str(p)]=work0
gzwrite(HERE/'summary.json.gz',Sout)
print('COUNTS',Sout['counts'])
for key,v in Sout['comparison'].items():
    print(key,'signed discrepancy median',v['signedDiscrepancy']['median'],'max',v['signedDiscrepancy']['max'],'within1%',v['within1percent'],'/',v['signedDiscrepancy']['n'])
    for m,x in v['pair'].items():print(' ',m,f"{x['median']:+.4f} bits {x['wins']}/{x['n']} wins")
    print('  best split',v['bestSplit'],'best all',v['bestAll'],'balanced regret',v['balancedRegretBits'])
    print('  workfront',v['front'])
    print('  all-pair ranks',Sout['rank'][key]['all'])
    print('  within-split ranks',Sout['rank'][key]['splits'])
print('WORK')
for p,u in Sout['work'].items():
    print('p',p,'balanced min scalar among splits',u['balancedMinScalarCount'],'/37')
    for m,v in u.items():
        if isinstance(v,dict):print(' ',m,'scalar ratio median',v['scalarRatio']['median'],'primitive ratio median',v['primitiveRatio']['median'])
