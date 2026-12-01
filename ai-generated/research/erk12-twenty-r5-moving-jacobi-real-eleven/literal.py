"""Original quartic word payouts and literal 20-stage reconstruction at the certified root."""
import json,runpy
from fractions import Fraction as F
from pathlib import Path
from os import environ
from root_cert import certificate,I,ROOT,rd
from verify import ip,ev,mul,nodal,dot,det3
bank=runpy.run_path(str(ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'/'physical.py'))
old,mat_solve,pad,s,plus,fput=(bank[k]for k in ('old','mat_solve','pad','s','plus','fput'))
REPO=Path(environ.get('RK_RESEARCH_DIR',ROOT))
def rds(v):return [rd(q)for q in v]
def rdm(m):return [rds(v)for v in m]

def readouts():
    Q,Y,lam,d,order,rho_lab,r_lab=certificate()
    G=[[I(0)for _ in range(7)]for _ in range(7)]
    Y,lam=rds(Y),rds(lam)
    D=rdm(d['D']);T=rdm(d['T']);S=rds(d['S']);first=rds(d['g'])
    for i in range(1,7):
        n=min(i-1,3)
        if n:
            M=[[D[j][k]for j in range(n)]for k in range(n)]
            b=[[T[i-2][j]]for j in range(n)]
            r=mat_solve(M,b)
            for j,row in enumerate(r,1):G[i][j]=rd(row[0])
        G[i][0]=rd(first[i]-dot(G[i][1:i],S[1:i])/S[0])
    X=rds(d['X']); ys=rds(d['Y']);w=rds(d['W'])
    gam=rdm([[z/l for z in rr]for rr,l in zip(G,w,strict=True)])
    r,rr=rd(d['r']),rd(d['rho'])
    # Rebuild the actual separate old rows; do not use the quotient for this check.
    oldlabs=[0,1,3,rho_lab,r_lab]
    L,DR=old(Y[1],Y[3],Y[rho_lab],Y[r_lab])
    L,DR=rdm(L),rdm(DR)
    cz=[Y[i]for i in oldlabs]
    pc=[z**3 for z in cz]
    c3=[dot(a,pc[:len(a)])for a in L]
    truep=[-dot(row,c3)for row in DR]+[I(0),I(F(1,4))]
    sigma=rds(d['sigma']); w4=[0]+sigma; j2=[I(0),-rr*r/3,(2*r-rr)/6]
    delta=[dot(rr,S)-ev(ip(sigma),y)for rr,y in zip(gam,ys,strict=True)]
    k=rd(d['k']); carry=rds(d['R'])
    errs=[s-k*t for s,t in zip(delta,carry,strict=True)]
    for j in range(5):
        h=[0]*j+[0,-1,1]
        hh=[ev(h,x)for x in X];II=[ev(ip(h),x)for x in X]
        mom=ev(ip(h),1)
        def E(p):
            xp=[ev(p,y)for y in ys]
            return sum(l*a*(dot(row,xp)-ev(ip(p),y))for l,a,row,y in zip(w,hh,gam,ys,strict=True))
        adj=[dot(hh,g)for g in zip(*G)]
        top=E(truep)+sum((c+l*(mom*x-vi))*dj for c,l,x,vi,dj in zip(adj,w,X,II,delta,strict=True))
        errs.extend([E(sigma),E(w4),E(j2),top])
    assert all(t.l<=0<=t.u and max(abs(t.l),abs(t.u))<F(1,10**18)for t in errs)
    print('literal old and scalar formulas cross-checked: 7 cubic and 20 separate/paired B6 values')
    print('all direct enclosure radii <= 10^-18; equality from the exact root and three guarded row solves')
    return Y,lam,order,oldlabs,L,DR,gam

def stage_check():
    Y,lam,order,oldlabs,L,DR,gam=readouts()
    so=(0,*order)
    W=[I(1)]*5+[I(-1)]*5+[lam[i]for i in so]
    A=L+[pad(v,5+i)for i,v in enumerate(L)]
    def measure(i):
        q=pad(s(fput(DR,Y[i],0),-1),18)
        q[10+so.index(i)]=I(1)
        for k,z in enumerate(oldlabs):
            if z==i:q[k]+=1/lam[i];q[5+k]-=1/lam[i]
        return rds(q)
    for i,lab in enumerate(so):
        rr=pad(fput(DR,Y[lab],1),18)
        if i:
            for j in range(i-1):
                rr=rds(plus(rr,s(measure(order[j]),gam[i-1][j])))
        assert all(x.l==x.u==0 for x in rr[len(A):])
        A.append(rds(rr[:len(A)]))
    S=[Y[i]for i in oldlabs]*2+[Y[i]for i in so]
    data=json.loads((REPO/'erk-continuous-five-eight'/'prefix.json').read_text())
    F0=[[I(x)for x in r]for r in data['A']]
    DF=[[I(x)for x in r]for r in data['Pi']]
    assert all(a.l==a.u==0 for a in [u-v for u,v in zip(fput(DF,I(1),1),pad(F0[-1],8),strict=True)])
    clock=[sum(v,I(0))for v in F0];ts=[]
    for i in range(17,-1,-1):
        x=1-S[i]
        rr=rds([W[j]*A[j][i]/W[i]for j in range(17,i,-1)])
        row=fput(DF,x,1)
        for u,v in zip(rr,ts,strict=True):row=rds(plus(row,s(fput(DF,v,0),-u)))
        F0.append(row+rr);clock.append(x);ts.append(x)
    raw=lambda j:8+17-j
    alias={raw(10):7}
    for j,k in enumerate(oldlabs):
        q=raw(10+so.index(k));alias[raw(5+j)]=alias.get(q,q)
    keep=[k for k in range(26)if k not in alias]
    assert len(F0)==26 and len(alias)==6 and len(keep)==20
    def fold(z):
        return [z[i]+sum((z[j]for j,v in alias.items()if v==i),I(0))for i in keep]
    rows=[[rd(z)for z in fold(pad(F0[i],26))]for i in keep]
    c=[rd(clock[i])for i in keep]
    b=[rd(z)for z in fold([I(0)]*8+list(reversed(W)))]
    assert all(v.l==v.u==0 for i,r in enumerate(rows)for v in r[i:])
    for j,r in enumerate(rows):
        for i in range(j):
            if (c[j]-c[i]).sign():continue
            assert any((a-b).sign()for a,b in zip(r,rows[i],strict=True)),(keep[i],keep[j])
    print('literal 26→20 strict with no additional physical row identifications')
    p=[x**5 for x in c]
    z=[dot(r,p)*x**5 for r,x in zip(rows,c,strict=True)]
    e=dot(b,z)-F(1,72)
    assert F(-245,10**8)<e.l and e.u<F(-243,10**8)
    print('original size-twelve residual on 5 leaves plus 6-bush:',e)
    print('PASS: the true depth-four construction is exact order eleven, not twelve')
    return rows,b,c

if __name__=='__main__':stage_check()
