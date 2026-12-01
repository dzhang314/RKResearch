"""Genuine depth-five independent probe check, fixed exact three-gate mesh."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    'erk12-twenty-r5-moving-jacobi-real-eleven'))
from fractions import Fraction as F
from root_cert import certificate,I,rd
from verify import data,ev,ip,det3,nodal,dot
from literal import mat_solve,rds,rdm

def paid_g(d):
    G=[[I(0)for _ in range(7)]for _ in range(7)]
    D,T,S,first=rdm(d['D']),rdm(d['T']),rds(d['S']),rds(d['g'])
    for i in range(1,7):
        n=min(i-1,3)
        if n:
            M=[[D[j][k]for j in range(n)]for k in range(n)]
            b=[[T[i-2][j]]for j in range(n)]
            rr=mat_solve(M,b)
            for j,v in enumerate(rr,1):G[i][j]=rd(v[0])
        G[i][0]=rd(first[i]-dot(G[i][1:i],S[1:i])/S[0])
    return G

def run():
    Q,Y,w,p,order,rho,r=certificate()
    assert (Y[r]**2*(2*Y[r]-3*Y[rho])/6).sign() and p['S'][0].sign()
    Q,Y,w=rds(Q),rds(Y),rds(w)
    absb=[]
    for tail in permutations(order[-3:]):
        oo=order[:4]+tail
        d=data(Y,w,Q,oo,rho,r)
        G=paid_g(d)
        X,Z,V=map(rds,(d['X'],d['Y'],d['W']))
        sig=rds(d['sigma'])
        f1=[I(0),I(0)]+sig
        f2=nodal([0,Y[rho]])
        h=nodal([0,1,X[-2],X[-1]])
        out=[]
        for u in (h,[I(0)]+h):
            H=rds([ev(u,x)for x in X[:-2]])+[I(0),I(0)]
            Ih=rds([ev(ip(u),x)for x in X])
            K=rds([dot(H,c)-a*b for c,a,b in zip(zip(*G),V,Ih,strict=True)])
            out.append([dot(K,rds([ev(f,y)for y in Z]))for f in (f1,f2)])
        det=out[0][0]*out[1][1]-out[0][1]*out[1][0]
        print('true depth-five fixed-donor determinant',oo,det,'guards',det.sign(),flush=True)
        if det.sign():absb.append(min(abs(det.l),abs(det.u)))
    assert len(absb)==6 and min(absb)>F(11,10**12)
    print('PASS: six determinants with absolute lower bound 11/10^12')
if __name__=='__main__':run()
