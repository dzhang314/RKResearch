"""True fifth-word span after first receiver ingress; exact homogenous affine solve."""
from pathlib import Path
import sys
from collections import Counter
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-f8-r7-lobatto-rough-ingress'))
from ingress import *

def linear(A,n):
    W,I=elim(A,n+1)
    if n in I:return None
    z=zer(n);ns=[]
    for row,i in zip(W,I,strict=False):z[i]=row[n]
    for j in range(n):
        if j in I:continue
        x=e(j,n)
        for row,i in zip(W,I,strict=False):x[i]=-row[j]
        ns.append(x)
    assert all(dt(row,z)==row[n] for row in A)
    assert all(not dt(row,x)for row in A for x in ns)
    return z,ns

def admissible(ans,j):
    if ans:
        z,ker=ans
        return bool(z[j] or any(v[j] for v in ker))
    return False

def affine_word(A,D):
    old,levels=words(A)
    basis,alpha,low,hi4=low_projection(old,levels)
    c=[sum(row,Z)for row in A];hi5=[]
    F=[old[k][0]for k in basis]
    for k in hi4:
      v,p=old[k]
      old['L'+k]=([dt(row,v)for row in A],intp(p))
      old['C'+k]=([a*b for a,b in zip(c,v)],[Z]+p)
      hi5.extend(['L'+k,'C'+k])
    M=solve(transpose(F),transpose([old[k][0]for k in hi5]))
    alpha.update(dict(zip(hi5,transpose(M),strict=True)))
    defs={k:pad(minus(old[k][1],[dt(row,old[k][0])for row in D]),6)for k in hi4+hi5}
    assert all(not g[0] for g in defs.values())
    sd=[];B=[]
    for k in hi4+hi5:
      g=defs[k][1:]
      if not B or not in_span(g,B):
         B.append(g);sd.append(k)
    assert len(sd)==5,sd
    CO=solve(transpose(B),transpose([p[1:]for p in defs.values()]))
    sr=dict(zip(defs,transpose(CO),strict=True))
    return old,basis,alpha,low,hi4,hi5,defs,sd,sr

def make_rel(data,s):
    old,basis,alpha,low,hi4,hi5,defs,sd,sr=data
    kts=low+hi4+hi5
    rel={k:project_new(old,basis,alpha,k,s)for k in kts}
    loweq=[r+[Z]for k in low if any(r:=rel[k])]
    loweq.append([O]*6+[-s,Z])
    # S^T coordinates, enough to certify that the normalized true new source
    # factors through the *actual* size-four and size-five deficit space.
    T=transpose([rel[k]for k in sd])
    debts=[minus(rel[k],[dt(sr[k],col)for col in T])+[Z]for k in hi4+hi5]
    debts=[row for row in debts if any(row)]
    return rel,loweq,debts

def run():
    hist=Counter()
    for ai in range(1,7):
      for ri in (1,2,4,5):
         A,D=reverse(mesh[ai],mesh[ri])
         data=affine_word(A,D)
         old,basis,alpha,low,hi4,hi5,defs,sd,sr=data
         for si,s in enumerate(mesh):
           rel,lower,debts=make_rel(data,s)
           for li in range(1,6):
             l=mesh[li]
             eqs=lower+[rel[k]+[ev(intp(defs[k]),l)]for k in hi4]
             stage=linear(eqs,7)
             if not admissible(stage,6):continue
             hist['first']+=1
             hist['first free',len(stage[1])]+=1
             norm=linear(eqs+debts,7)
             if not admissible(norm,6):continue
             hist['factor']+=1
      print('exact old rough clock index',ai,'cumulative first choices',hist['first'],flush=True)
    assert hist=={'first':360,('first free',0):300,('first free',1):60}
    print('all 360 first feasible fibres fail true normalized fourth/fifth factorization')
    print('PASS: 300 singleton and 60 full one-parameter fibres, not sampled parameters')

if __name__=='__main__':
    run()
