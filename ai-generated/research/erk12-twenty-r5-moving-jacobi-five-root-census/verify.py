"""Exact certificate for five additional measured three-gate roots and all thirty tails."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-moving-jacobi-six-tail-lock'))
from depth5 import paid_g
from root_cert import evaluate,inv,mid,maxabs,I,rd,Qcoef,masses,data,deriv,det3
from literal import rds
from verify import ev,ip,nodal,dot

def certify(c):
    n=10
    p=list(map(F,c['params']+c['nodes']))
    oo=tuple(c['order'])
    rho,r=c['rho'],c['r']
    e=F(1,10**35)
    X=[I(u-e,u+e)for u in p]
    FC,J0=evaluate([I(u)for u in p],oo,rho,r)
    _,J=evaluate(X,oo,rho,r)
    find=inv([[mid(v)for v in row]for row in J0])
    P=2**175
    V=[[F(round(t*P),P)for t in row]for row in find]
    norm=max(sum(maxabs(F(k==j)-sum(V[k][i]*J[i][j]for i in range(n)))for j in range(n))for k in range(n))
    move=max(maxabs(sum(x*y for x,y in zip(row,FC,strict=True)))for row in V)
    assert norm<F(1,10**10) and move<F(1,10**55)
    assert move+norm*e<e
    Q=rds(Qcoef(*X[:3]));Y=rds([I(0)]+X[3:])
    assert 0<Y[1].l and Y[-1].u<1 and all(t.u<u.l for t,u in zip(Y,Y[1:]))
    assert all(ev(deriv(Q),y).sign()for y in Y[1:])
    w=rds(masses(Y))
    assert all(z.l>F(1,100)for z in w)
    assert rho!=r and oo[0] not in (rho,r)
    assert (Y[r]**2*(2*Y[r]-3*Y[rho])/6).sign()
    avail=[j for j in range(1,8)if j not in (rho,r)]
    a=next(j for j in avail if (2*Y[rho]-3*Y[j]).sign())
    b=next(j for j in avail if j!=a)
    assert (Y[a]*Y[a]*Y[b]*Y[rho]**2*(Y[a]-Y[b])/(2*(3*Y[a]-2*Y[rho]))).sign()
    return Q,Y,w,oo,rho,r,(a,b)

def run():
    centers=json.loads(Path(__file__).with_name('centers.json').read_text())
    assert [q['id']for q in centers]==[0,1,2,4,5]
    results=[]
    for c in centers:
        Q,Y,w,order,rho,r,old=certify(c)
        bounds=[]
        for tails in permutations(order[-3:]):
            o=order[:4]+tails
            d=data(Y,w,Q,o,rho,r)
            DD=d['D']
            assert all(z.sign()for z in (
              d['S'][0],d['k'],DD[0][0],DD[0][0]*DD[1][1]-DD[0][1]*DD[1][0],det3(DD[:3])))
            G=paid_g(d)
            X,Z,V=map(rds,(d['X'],d['Y'],d['W']))
            sig=rds(d['sigma'])
            f1=[I(0),I(0)]+sig
            f2=nodal([I(0),Y[rho]])
            p=nodal([I(0),I(1),X[-2],X[-1]])
            out=[]
            for h in (p,[I(0)]+p):
                H=rds([ev(h,x)for x in X[:-2]])+[I(0),I(0)]
                Ih=rds([ev(ip(h),x)for x in X])
                K=rds([dot(H,c)-a*b for c,a,b in zip(zip(*G),V,Ih,strict=True)])
                out.append([dot(K,rds([ev(f,y)for y in Z]))for f in (f1,f2)])
            a,b=out
            det=a[0]*b[1]-a[1]*b[0]
            assert det.sign() and min(abs(det.l),abs(det.u))>F(1,10**13)
            bounds.append(min(abs(det.l),abs(det.u)))
        assert len(bounds)==6
        results.extend(bounds)
        print('exact root',c['id'],'early labels',order[:4],'old rho,r',rho,r,
              'guards a,b',old,'six tails, min abs',float(min(bounds)),flush=True)
    assert len(results)==30
    print('PASS: five actual guarded exact roots, thirty genuine depth-five tail vetoes')

if __name__=='__main__':run()
