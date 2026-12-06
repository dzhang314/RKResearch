#!/usr/bin/env python3
"""Replay the one alternate-RHS guard failure at exact binary11 operands."""
from run import *
from models import physical
m=next(x for x in read(BASE/'catalog.json')if x['id']=='moving-mesh-equidistribution');P=Program(m)
T=next(x for x in read(BASE/'format-tables.json.gz')if x['id']=='TanYam7');H=Q(m['h']);x=tuple(map(Q,m['states'][2]))
def go(tb,bits,direct):
    A,b=qt(T['rounded'][str(tb)]);y=qstate(x,11)if tb==11 else x
    inc,out,bad=stepper(P,(A,b),bits,physical_mode=direct)(0,y,H)
    with G.context(precision=bits):
        F=G.mpfr;zero=F(0);v=tuple(map(F,y));h=F(H);K=[];mins=[]
        f=P.evaluator(F)
        for row in A:
            z=[zero]*P.d
            for j,a in enumerate(row):
                if a:z=[u+F(a)*w for u,w in zip(z,K[j])]
            Y=tuple(a+h*w for a,w in zip(v,z))if row else v
            mins.append(min(c+sum(co*Q(Y[i])for i,co in r)for _,c,r in P.guards))
            t=h*sum((F(a)for a in row if a),zero)
            K.append(tuple(physical(m['id'],t,Y,lambda a,b:F(a)/F(b)))if direct else f(t,Y))
    outputGuards=[(label,c+sum(a*Q(out[i])for i,a in r))for label,c,r in P.guards]
    label,mi=min(outputGuards,key=lambda r:r[1])
    return dict(tableBits=tb,arithmeticBits=bits,RHS='direct'if direct else 'expanded',guardFailure=bad,
       minimumStageGuard=str(min(mins)),minimumOutputGuard=str(mi),minimumLabel=label,output=list(map(lambda a:str(Q(a)),out)))
R=[go(11,11,False),go(11,11,True),go(11,320,False),go(320,320,True)]
assert R[0]['guardFailure']==False and R[1]['guardFailure']==True
assert Q(R[1]['minimumStageGuard'])>0 and Q(R[1]['minimumOutputGuard'])<0
assert all(not v['guardFailure']for v in R[2:])
dump(BASE/'physical-guard-diagnostic.json',dict(model=m['id'],method='TanYam7',state=2,h=str(H),records=R))
print([(v['arithmeticBits'],v['RHS'],v['minimumStageGuard'],v['minimumOutputGuard'])for v in R])
