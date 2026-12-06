#!/usr/bin/env python3
"""Independent reference replay, conservative structural ledger, guard diagnostic."""
import sys,importlib.util,json,gzip,hashlib,argparse
from pathlib import Path
from analytic_program import Program,BASE,Q,G,read,dump,calibration,refs_one
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def refs():
    C=calibration();assert C==read(BASE/'calibration-checks.json')
    R=read(BASE/'references.json.gz');M=read(BASE/'catalog.json');assert len(R)==len(M)
    for m,r in zip(M,R):assert refs_one(m)==r,(m['id'],'reference replay mismatch')
    return dict(exactControls=len(C),models=len(R),localEndpoints=sum(len(r['local'])for r in R),localSegments=sum(r['localSegments']for r in R),
                globalEndpoints=len(R),globalSegments=sum(len(r['globalReference']['certificates'])for r in R),referenceSHA256=sha(BASE/'references.json.gz'))
def structural(root):
    # Reuse the frozen exact analytic grammar, without widening it ad hoc.
    p=root/'erk-accuracy-analytic-structural-census'
    args=sys.argv[:];paths=sys.path[:]
    try:
        sys.argv=['audit','--census',str(root/'erk-accuracy-measures-structure-census'),'--gaps',str(root/'erk-accuracy-measures-gap-holdout'),
          '--application',str(root/'erk-accuracy-measures-application-atlas'),'--trajectory','/nonexistent','--wheel','/nonexistent']
        E=load('exp_census',p/'exp_census.py');sys.modules['exp_census']=E;A=load('analytic_audit',p/'analytic_audit.py')
        old=read(p/'analytic-census.json.gz')['examples'];rows=[]
        for m in read(BASE/'catalog.json'):
            x=tuple(E.sp.symbols(m['variables']))+(E.sp.Symbol('t'),);f=[E.sp.sympify(v,locals={str(z):z for z in x})for v in m['equations']]
            try:
                h,can,e=E.symbolic(x,f);h2,can2,e2=E.symbolic(x,A.changed(x,f));assert h==h2
                rows.append(dict(id=m['id'],status='accepted',signature=h,coordinateReplay=True,oldCollisions=old.get(h,[]),numericReplayMax=max(e,e2)))
            except (E.C.Unresolved,TypeError,ValueError,KeyError,ZeroDivisionError,NotImplementedError,AttributeError)as ex:
                rows.append(dict(id=m['id'],status='unresolved',reason=str(ex)))
        prior=read(root/'erk-accuracy-memory-electrodiffusion-holdout'/'structural-audit.json')['newConservativeTotal']
        new={r['signature']for r in rows if r['status']=='accepted' and not r['oldCollisions']}
        return dict(priorConservativeCount=prior,newAcceptedSignatures=len(new),newConservativeTotal=prior+len(new),newSourceFormulations=len(rows),
            unresolved=sum(r['status']=='unresolved'for r in rows),rows=rows,
            scope='Coarse structural support ledger only. The three unresolved analytic compositions receive no new signature credit. Not an independent population or arbitrary conjugacy classification.')
    finally:
        sys.argv[:]=args;sys.path[:]=paths
def diagnostic(methodSource):
    M=read(BASE/'catalog.json')[0];P=Program(M);y=tuple(map(Q,M['states'][0]));h=Q(M['h'])
    T=next(z for z in read(methodSource/'format-tables.json.gz')if z['id']=='TanYam7')
    def diag(q,fmt,oracle):
        with G.context(precision=q):
            F=G.mpfr;zero=F(0);A,b=T['rounded'][fmt];A=tuple(tuple((j,F(Q(v)))for j,v in enumerate(r)if Q(v))for r in A)
            b=tuple((j,F(Q(v)))for j,v in enumerate(b)if Q(v));u=tuple(map(F,y));f=P.evaluator(F);mins={z[0]:None for z in P.guards}
            def guard(v,step,stage):
                for label,c,row in P.guards:
                    a=c+sum(w*Q(v[i])for i,w in row)
                    if mins[label] is None or a<mins[label]:mins[label]=a
                    if a<=0:return dict(step=step,stage=stage,label=label,margin=str(a),state=list(map(lambda x:str(Q(x)),v)))
            for n in range(8):
                t=F(n*h);hh=F(h);K=[]
                def comb(row):
                    z=[zero]*P.d
                    for j,a in row:z=[p+a*x for p,x in zip(z,K[j])]
                    return tuple(hh*x for x in z)
                for i,row in enumerate(A):
                    v=tuple(p+x for p,x in zip(u,comb(row)))if row else u
                    bad=guard(v,n,i+1)
                    if bad:return dict(bits=q,format=fmt,oracle=oracle,firstFailure=bad,minima={k:str(v)for k,v in mins.items()})
                    cc=sum((a for j,a in row),zero);ss=t+hh*cc;K.append(P.oracle(q,ss,v)if oracle else f(ss,v))
                u=tuple(a+b for a,b in zip(u,comb(b)));bad=guard(u,n,'output')
                if bad:return dict(bits=q,format=fmt,oracle=oracle,firstFailure=bad,minima={k:str(v)for k,v in mins.items()})
            return dict(bits=q,format=fmt,oracle=oracle,firstFailure=None,minima={k:str(v)if q<=53 else float(v)for k,v in mins.items()})
    out=[diag(320,'320',False),diag(320,'11',False),diag(11,'11',False),diag(11,'11',True)]
    assert all(x['firstFailure'] is None for x in out[:2])
    assert out[2]['firstFailure']['margin']=='-9/256' and out[3]['firstFailure']['margin']=='-15/256'
    return out
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');args=a.parse_args()
    source=args.source.resolve();results={'reference-replay':refs(),'structural-audit':structural(source),'guard-diagnostic':diagnostic(source/'erk-accuracy-memory-electrodiffusion-holdout')}
    for k,v in results.items():
        if args.write:dump(BASE/(k+'.json'),v)
        print(k,json.dumps(v,ensure_ascii=False,separators=(',',':')))
