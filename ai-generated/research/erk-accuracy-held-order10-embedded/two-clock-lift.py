"""Numerical fixed-clock illustration of the exact linear-lift criterion.
This is not a certificate of feasibility or infeasibility.
"""
import json
from pathlib import Path
import subprocess
import numpy as np

# Share the existing tree enumeration and exact decimal input reader.
js='''const {build}=require('./interval.cjs');const x=require('fs').readFileSync('Zhang10.txt','utf8').trim().split(/\\s+/);const B=build(x,null,0,9);const f=v=>Number(v[0])/Number(B.Q);console.log(JSON.stringify({W:B.W.map(r=>r.map(f)),T:B.T,A:B.A.map(r=>r.map(f))}));'''
x=json.loads(subprocess.check_output(['node','-e',js],cwd=Path(__file__).parent,text=True))
W=np.array(x['W']);T=x['T'];O=np.array([t['k'] for t in T]);c=np.array(list(map(sum,x['A'])))
_,_,V=np.linalg.svd(W[O<=7],full_matrices=True);K=V[-2:].T;K=K@np.linalg.inv(K[[9,14]])
ext={t['kids'][0]:i for i,t in enumerate(T) if len(t['kids'])==1}
ids=np.where(O<=7)[0];ids8=np.where(O<=8)[0]

def lift(z,w,beta):
    v=K@np.array([1,beta]);d=v/((c-z)*(c-w))
    d=np.r_[d,-(w-c)@d/(w-z),-(c-z)@d/(w-z)]
    d*=1.42919103154255e-6/(d@np.r_[c,z,w]**10)
    m=v/(c-z);p=W@m/m.sum();m=v/(c-w);q=W@m/m.sum()
    M=[];rhs=[]
    for j in ids:
        M.append(np.r_[W[j],np.zeros(17)]);rhs.append(p[ext[j]])
        M.append(np.r_[np.zeros(16),W[j],p[j]]);rhs.append(q[ext[j]])
    for j in ids8:
        M.append(np.r_[d[16]*W[j],d[17]*W[j],d[17]*p[j]])
        rhs.append(-(W[ext[j]]@d[:16]))
    M=np.array(M);rhs=np.array(rhs);a=np.linalg.lstsq(M,rhs,rcond=1e-12)[0]
    mult=[];grade9=[]
    for i,t in enumerate(T):
        if len(t['kids'])<=1:continue
        pp=np.prod([p[ext[j]] for j in t['kids']]);qq=np.prod([q[ext[j]] for j in t['kids']])
        if t['k']<=8:mult.extend([abs(pp-p[i]),abs(qq-q[i])])
        else:grade9.append((float(abs(W[i]@d[:16]+d[16]*pp+d[17]*qq)),t['name']))
    return dict(clocks=[z,w],beta=beta,gain=float(np.abs(d).sum()),max_multiplicativity_residual=float(max(mult)),linear_rank=int(np.linalg.matrix_rank(M,tol=1e-12)),max_tap=float(np.max(abs(a))),linear_residual=float(np.max(abs(M@a-rhs))),max_grade9_branch_residual=max(grade9))

if __name__=='__main__':
    print(json.dumps([lift(z,w,b) for z,w,b in [(.01,.03444,0),(.01,.99,0),(.1,.9,0),(.01,.03444,.02)]],indent=2))
