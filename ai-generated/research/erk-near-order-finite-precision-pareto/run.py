#!/usr/bin/env python3
"""Actual RNE operation tapes, exact intended/stored maps and certified true-flow errors."""
from families import *
from rkstep import Program,cast,rawrep,runraw,rungroup
import argparse,time
D=json.loads((BASE/'design.json').read_text());MODELS=json.loads((BASE/'models.json').read_text());TABS=gzread(BASE/'tableaux.json.gz')
QPS=D['precisions'];HP=320
def raw(T):
 return rawrep(cast(T))
def gr(T):return cast(grouped_repr(T))
def opt(T,q):
 with G.context(precision=q):return cast(grouped_repr(T,G.mpfr))
def sumsq(v):return sum(x*x for x in v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def relsq(a,b,den):return sumsq(sub(a,b))/den
def log_rms(v):
 v=sum(v)/len(v);return float(G.log2(v)/2)if v else None
def summarize(v):
 # 8 states x channel x output convention.
 return {'all':[[log_rms([x[i][j]for x in v])for j in (0,1)]for i in range(len(v[0]))],
         'halves':[[[log_rms([x[i][j]for x in v[a:b]])for j in (0,1)]for i in range(len(v[0]))]for a,b in [(0,4),(4,8)]]}
def hpstep(T,mode,P,y,h,q=HP):
 with G.context(precision=q):
  yy=tuple(map(G.mpfr,y));hh=G.mpfr(h)
  inc=runraw(raw(T),P,yy,hh)if mode=='raw'else rungroup(gr(T),P,yy,hh)
  return inc,add(yy,inc)
def actual(rep,mode,P,y,h,q):
 with G.context(precision=q):
  yy=tuple(map(G.mpfr,y));hh=G.mpfr(h)
  inc=runraw(rep,P,yy,hh)if mode=='raw'else rungroup(rep,P,yy,hh)
  return inc,add(yy,inc)
def block(mi,j):
 m=MODELS[mi];P=Program(m);h=Q(m['hs'][j]);path=BASE/f'truth-{mi:02d}.json.gz'
 truths=gzread(path)['references'];ref={z['state']:z for z in truths if z['step']==j}
 Y=[tuple(map(Q,r))for r in m['frozenStates']]
 vals=[];maxReplay=0.;ncheck=0;steps=0;maxReferenceRatio=0.;start=time.monotonic()
 with G.context(precision=448):
  states=[]
  for i,y in enumerate(Y):
   z=tuple(map(Q,ref[i]['endpoint']));inc=tuple(a-b for a,b in zip(z,y))
   X=tuple(map(G.mpfr,inc)),tuple(map(G.mpfr,z))
   den=[sumsq(w)for w in X];assert all(v>0 for v in den)
   rad=G.mpfr(Q(ref[i]['certifiedRadiusUpper']))*G.sqrt(len(y))
   states.append((y,X,den,rad))
  for idx,(n,meta)in enumerate(TABS.items()):
   T=load(meta);near=meta['kind']=='near';Rs={q:roundT(T,q)for q in QPS}
   Gs={q:grouped(T,q)for q in QPS}if near else {}
   AR={};AG={};AI={};HR={};HG={}
   for q in QPS:
    with G.context(precision=q):
     AR[q]=raw(Rs[q])
     if near:AG[q]=gr(Rs[q]);AI[q]=opt(T,q)
    with G.context(precision=HP):
     HR[q]=raw(Rs[q])
     if near:HG[q]=gr(Gs[q])
   with G.context(precision=HP):T0=raw(T)
   ideal=[];rawrows={q:[]for q in QPS};samerows={q:[]for q in QPS};intentrows={q:[]for q in QPS}
   checkIt=(near and meta['exponent'] in (4,24,44)and meta['phase']=='1')or not near
   for si,(y,X,den,rad)in enumerate(states):
    with G.context(precision=HP):
     yy=tuple(map(G.mpfr,y));hh=G.mpfr(h);inc=runraw(T0,P,yy,hh);U=(inc,add(yy,inc))
    ideal.append([[relsq(U[l],X[l],den[l])for l in (0,1)]])
    if checkIt and si==0:
     C=hpstep(T,'raw',P,y,h,448)
     for a,b in zip(U,C):maxReplay=max(maxReplay,float(G.sqrt(sumsq(sub(a,b))/max(sumsq(b),G.mpfr(1e-100)))))
     ncheck+=1
    for q in QPS:
     with G.context(precision=HP):
      yy=tuple(map(G.mpfr,y));hh=G.mpfr(h);v=runraw(HR[q],P,yy,hh);R=(v,add(yy,v))
      if near:w=rungroup(HG[q],P,yy,hh);S=(w,add(yy,w))
     F=actual(AR[q],'raw',P,y,h,q);steps+=1
     def errors(F,R):
      c=[];a=[];total=[]
      for l in (0,1):
       cv=sub(R[l],U[l]);av=sub(F[l],R[l]);tv=sub(F[l],X[l]);tr=sub(U[l],X[l])
       # Signed arithmetic/storage/truncation decomposition, not quadrature addition.
       rem=sumsq(sub(tv,add(add(tr,cv),av)))
       assert rem<=G.exp2(-700)*max(sumsq(tv),sumsq(cv),sumsq(av),sumsq(tr),1),(m['id'],n,q,j)
       c.append(sumsq(cv)/den[l]);a.append(sumsq(av)/den[l]);total.append(sumsq(tv)/den[l])
      return [c,a,total]
     rawrows[q].append(errors(F,R))
     for l in (0,1):
      mag=G.sqrt(sumsq(sub(F[l],X[l])))
      if mag:maxReferenceRatio=max(maxReferenceRatio,float(rad/mag))
     if near:
      Fg=actual(AG[q],'group',P,y,h,q);Fi=actual(AI[q],'group',P,y,h,q);steps+=2
      samerows[q].append(errors(Fg,R));intentrows[q].append(errors(Fi,S))
     if checkIt and si==0 and q in (11,53,113):
      comps=[(R,hpstep(Rs[q],'raw',P,y,h,448))]
      if near:
       comps.append((S,hpstep(Gs[q],'group',P,y,h,448)))
       # Algebraic equivalence of same-stored grouping at higher precision.
       comps.append((R,hpstep(Rs[q],'group',P,y,h,448)))
      for p0,p1 in comps:
       for a,b in zip(p0,p1):maxReplay=max(maxReplay,float(G.sqrt(sumsq(sub(a,b))/max(sumsq(b),G.mpfr(1e-100)))))
       ncheck+=1
    # end formats
   o={'method':n,'ideal':summarize(ideal),'formats':{}}
   for q in QPS:
    z={'raw':summarize(rawrows[q])}
    if near:z.update(sameGrouped=summarize(samerows[q]),groupedIntent=summarize(intentrows[q]))
    o['formats'][str(q)]=z
   vals.append(o)
   if idx%70==69:print(mi,j,idx+1,'methods',round(time.monotonic()-start,1),'s',flush=True)
 assert maxReplay<2.**-140,(m['id'],j,maxReplay)
 assert maxReferenceRatio<1e-8,(m['id'],j,maxReferenceRatio)
 packet=dict(model=m['id'],step=j,h=str(h),cells=vals,report=dict(actualStepRecords=steps,HPChecks=ncheck,maxRelativeHPReplay=maxReplay,maxReferenceUncertaintyOverActual=maxReferenceRatio))
 gzwrite(BASE/f'run-{mi:02d}-{j}.json.gz',packet)
 print(m['id'],j,packet['report'],round(time.monotonic()-start,1),'seconds',flush=True)
def main():
 a=argparse.ArgumentParser();a.add_argument('--models',type=int,nargs='+');a.add_argument('--step',type=int);q=a.parse_args()
 for i in q.models if q.models is not None else range(len(MODELS)):
  for j in (q.step,)if q.step is not None else (0,1,2):
   if (BASE/f'run-{i:02d}-{j}.json.gz').exists():continue
   block(i,j)
if __name__=='__main__':main()
