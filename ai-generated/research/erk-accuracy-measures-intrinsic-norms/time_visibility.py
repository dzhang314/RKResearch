#!/usr/bin/env python3
"""Exact time/state derivative-support visibility + conditional norm tests.
No trajectory solves; actual loss records are inherited from existing controls."""
from pathlib import Path
import sys,ast,math,json
from collections import Counter,defaultdict
from functools import lru_cache
import numpy as np
import sympy as sp
from norms_compare import *
INF=99
def cover(a,b,S):return any(a<=x and b<=y for x,y in S)
@lru_cache(None)
def visible(t,S):
    k=sum(not z for z in t);ell=len(t)-k
    return any(cover(a,k+ell-a,S)for a in range(k+1)) and all(visible(z,S)for z in t)
def support_reduce(c):
    c=set(c);return tuple(sorted(x for x in c if not any(x!=y and x[0]<=y[0]and x[1]<=y[1]for y in c))) or ((0,0),)
def eval_ast(node,env):
    if isinstance(node,ast.Expression):return eval_ast(node.body,env)
    if isinstance(node,ast.Constant):assert type(node.value)is int;return sp.Integer(node.value)
    if isinstance(node,ast.Name):return env[node.id]
    if isinstance(node,ast.UnaryOp):
        x=eval_ast(node.operand,env)
        if isinstance(node.op,ast.USub):return -x
        if isinstance(node.op,ast.UAdd):return x
    if isinstance(node,ast.BinOp):
        a,b=eval_ast(node.left,env),eval_ast(node.right,env)
        if isinstance(node.op,ast.Add):return a+b
        if isinstance(node.op,ast.Sub):return a-b
        if isinstance(node.op,ast.Mult):return a*b
        if isinstance(node.op,ast.Div):return a/b
        if isinstance(node.op,ast.Pow):return a**b
    if isinstance(node,ast.Call):assert isinstance(node.func,ast.Name) and len(node.args)==1 and not node.keywords;return env[node.func.id](eval_ast(node.args[0],env))
    raise ValueError(node)
def expressions(s):
    x=list(sp.symbols(s['variables']));t=sp.Symbol('__time')
    env={k:v for k,v in zip(s['variables'],x)}
    if 't' not in env:env['t']=t
    env.update({k:getattr(sp,k)for k in ('sin','cos','exp','sqrt','tanh','cosh')})
    for k,e in s.get('aux',[]):env[k]=eval_ast(ast.parse(e,mode='eval'),env)
    return [eval_ast(ast.parse(e,mode='eval'),env)for e in s['equations']],x,t
def sup(s):
    es,x,t=expressions(s);c=[];uses=any(t in e.free_symbols for e in es)
    def degree(e,vars):
        if not(e.free_symbols&set(vars)):return 0
        try:return min(INF,int(sp.Poly(e,*vars).total_degree()))
        except (sp.PolynomialError,TypeError,ValueError):return INF
    for e in es:
        # First try polynomial in state with exact time-dependent coefficients.
        try:
            z=sp.Poly(e,*x)
            for powers,a in z.terms():c.append((degree(a,[t]),sum(powers)))
            continue
        except sp.PolynomialError:pass
        # Or polynomial in time with general state coefficients. Conservative
        # rectangles if neither form is polynomial; never exclude an unknown derivative.
        if t not in e.free_symbols:c.append((0,INF));continue
        try:
            for (j,),a in sp.Poly(e,t).terms():c.append((j,degree(a,x)))
        except sp.PolynomialError:c.append((INF,INF))
    return support_reduce(c),uses
def test_counts():
    classes={'autonomous affine':((0,1),),'constant matrix forced':((0,1),(INF,0)),'variable affine':((INF,1),),
             'nonautonomous quadratic':((INF,2),),'time-polynomial affine 1':((1,1),),'quadrature':((INF,0),),'all':((INF,INF),)}
    for n in range(2,11):
        z={name:sum(visible(t,S)for t in trees(n))for name,S in classes.items()}
        assert z['autonomous affine']==z['quadrature']==1
        assert z['constant matrix forced']==n-1 and z['variable affine']==2**(n-2)
        assert z['all']==len(trees(n));print(n,z)
def exact_clock_calibration():
    tab=([[],[Q(2,5)],[Q(-1,3),Q(3,4)]],[Q(1,6),Q(-1,3),Q(7,6)]);A,b=tab;h=Q(1,7);W=weights(tab)
    support=[((0,2),),((0,1),(INF,0)),((INF,1),),((2,2),),((INF,2),)]
    count=0
    for S in support:
      for n in range(1,8):
        for t in trees(n):
          if not visible(t,S):continue
          rows=[]
          def allocate(t):
            ell=sum(bool(z)for z in t);k=len(t)-ell
            a=next(j for j in range(k+1)if cover(j,k+ell-j,S))
            state=list(t)
            for _ in range(a):state.remove(())
            child=[allocate(z)for z in state];i=len(rows);rows.append((a,child));return i
          i=allocate(t);st=[]
          for row in A:
            tau=h*sum(row)
            y=[h*sum(a*st[j][k]for j,a in enumerate(row))for k in range(len(rows))]
            st.append([tau**q*math.prod(y[j]for j in ids)for q,ids in rows])
          value=h*sum(a*z[i]for a,z in zip(b,st));assert value==h**n*W(t);count+=1
    print('Exact nonautonomous stage/clock calibration cases',count)
def conditional_score(method,S):
    n=method['p']+1;ts=trees(n);mask=[i for i,t in enumerate(ts)if visible(t,S)];r=method['r'];pi=[Q(n,fac(ts[i])*sym(ts[i]))for i in mask]
    if not mask:return {'restrictedMax':Q(0),'conditionalRMS':Q(0),'restrictedSymL2':Q(0)}
    return {'restrictedMax':max(abs(r[i])for i in mask),'conditionalRMS':sum(v*r[i]**2 for v,i in zip(pi,mask))/sum(pi),
            'restrictedSymL2':sum((r[i]/(fac(ts[i])*sym(ts[i])))**2 for i in mask)}
def main(base,atlas,factor):
    test_counts();exact_clock_calibration();sys.path.insert(0,str(factor));from earth_atlas import S as earth
    meta={s['id']:s for s in json.loads((atlas/'catalog.json').read_text())+earth}
    ss={m:sup(s)for m,s in meta.items()}
    print('nonautonomous support diagnoses')
    for m,(S,na) in ss.items():
        if na:print(m,S,'grade6--9',[sum(visible(t,S)for t in trees(n))for n in (6,7,8,9)])
    # Verify support exclusions against independent actual atlas mixed jets.
    max_out=0.;checked=0
    for p in range(5,9):
        npz=H/'atlas-mid-grams.npz' if p in (6,7) else COV/'atlas-grams.npz'
        Gm=np.load(npz)
        for key in Gm.files:
            if not key.startswith(f'p{p}/'):continue
            m=key.split('/',1)[1].split('/1')[0];S,_=ss[m]
            d=np.diag(Gm[key]);mask=[i for i,t in enumerate(trees(p+1))if not visible(t,S)]
            if mask:max_out=max(max_out,float(max(abs(d[i])for i in mask)));checked+=1
    assert max_out<1e-20;print('invisible atlas diagonal cross-check',checked,max_out)
    M=make_methods(base,atlas,factor);out={}
    for g,ms in M.items():
        ismix=g.startswith('mixture@');issix=g.startswith('six@');p=next(iter(ms.values()))['p']
        if ismix:frames=actual_pedigree(factor,atlas,g.split('@')[1])
        elif issix:frames=actual_matched(atlas,g.split('@')[1])
        else:frames=actual_named(atlas,p)
        pairs=pairset(ms,not issix);res={};alln=len(trees(p+1));groups=defaultdict(lambda:defaultdict(list));info=defaultdict(set)
        for lab,loss in frames:
            m=lab[4] if ismix else lab[3];S,na=ss[m];nt=sum(visible(t,S)for t in trees(p+1));subtypes=['all','nonautonomous'if na else 'autonomous']
            if nt<alln:subtypes.append('restricted')
            # All signs exact on intrinsic score candidates.
            score={n:{**q['m'],**conditional_score(q,S)}for n,q in ms.items()}
            for a,b,k in pairs:
                if a not in loss or b not in loss:continue
                t=sign(rounded(loss[a])-rounded(loss[b]))
                if not t:continue
                for flag in subtypes:
                    info[flag].add(m)
                    for name in ('relativeMax','restrictedMax','symL2','restrictedSymL2','recursiveRMS','conditionalRMS'):
                        groups[flag][name].append((lab+(k,), (1+t*sign(score[a][name]-score[b][name]))/2))
        for flag,obs in groups.items():res[flag]={'nModels':len(info[flag]),'metrics':{k:nested(v)for k,v in obs.items()}}
        out[g]=res;print(g,res,flush=True)
    (H/'time-results.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    (H/'time-supports.json').write_text(json.dumps({m:{'maximalDegrees':S,'nonautonomous':na}for m,(S,na)in ss.items()},sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main(*(Path(s).resolve()for s in sys.argv[1:4]))
