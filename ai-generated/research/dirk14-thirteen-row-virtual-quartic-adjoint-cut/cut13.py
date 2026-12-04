from itertools import combinations
from linkfront import *

def back(f):
    F=pri(f)
    return add([pp(F,O)],F,-1)

def run():
    bx, *_=contraction(scal,['.1424360513','.0390141347'],2,radius='1e-120')
    g=scal(*bx,True)
    v,P0,M0,L0,wt=g['vs'],g['p'],g['M0'],g['L0'],g['wt']
    W=[wt[i] for i in (1,3,5,6)]
    assert min(wt)>0
    co=[hull(v[:i]+v[i+1:]) for i in range(4)]
    k=[g['fun'](0,c)/nz(pp(c,z)) for c,z in zip(co,v)]
    D=back(mul([O,-O],P0))
    [nz(a) for a in k];nz(pp(P0,O))
    check([q-w*pp(M0,z)*pp(D,z) for q,w,z in zip(k,W,v)],'1e-85')
    print('four nonzero virtual values of adjoint primitive D',*[pp(D,z).str(10) for z in v])
    def forms(coeff):
        C=inter(v,[d*pp(D,z) for d,z in zip(coeff,v)])
        pi=add(C,P0,-pp(C,O)/pp(P0,O));Jpi=back(pi)
        mu=[sum((q*d*z**j for q,d,z in zip(k,coeff,v)),Z) for j in range(5)]
        la=[pp(pri(mul(pi,pri([Z]*j+M0))),O) for j in range(4)]
        check([x-sum((w*pp(M0,z)*pp(Jpi,z)*z**j for w,z in zip(W,v)),Z) for j,x in enumerate(la)],'1e-87')
        check([x-sum((w*pp(pi,t)*pp(pri([Z]*j+M0),t) for t,w in zip(g['nodes'],wt)),Z) for j,x in enumerate(la)],'1e-87')
        check([x-pp(pri([Z]*j+mul(pi,M0)),O) for j,x in enumerate(mu)],'1e-86')
        return mu,la
    def minors(rows):
        return [determinant([[r[i] for i in ix] for r in rows]) for ix in combinations(range(4),3)]
    nu,lam=forms([O]*4)
    Mc=minors([nu[:4],nu[1:],lam]);nz(Mc[1])
    print('constant U: the (0,1,3) minor',Mc[1].str(11))
    s=[forms([c[i] for c in co]) for i in range(4)]
    mu=[[r[0][j] for r in s] for j in range(4)]
    la=[[r[1][j] for r in s] for j in range(4)]
    F=[]
    for ix in combinations(range(4),3):
        cp=[Z]*7
        for kk in range(3):
            i,j,l=[ix[(kk+t)%3] for t in range(3)]
            cp=add(cp,add(mul(mu[j],la[l]),mul(mu[l],la[j]),-1),L0[i])
        # Coefficient of degree six is det(L0,L0,leading(lambda)) identically.
        check([cp[6]],'1e-95')
        F.append(cp[:6]) # keep degree-five coefficients including all intervals containing zero
    for h in [-O/2,2*O]:
        cols=[pp(c,h) for c in co];nu,lam=forms(cols)
        # h-z rather than z-h scales the nonconstant row by a shared minus sign.
        check([x-y for x,y in zip(minors([L0,nu[:4],lam]),[pp(f,h) for f in F])],'1e-90')
        check([nu[j+1]-h*nu[j]+pp(P0,h)*L0[j] for j in range(4)],'1e-90')
    rows=[]
    for f in F[:2]:
        for j in range(5):rows.append([Z]*j+f+[Z]*(4-j))
    R=M(rows).det();nz(R)
    print('finite root: common-zero 10 by 10 Sylvester determinant',R.str(11))
    print('both polynomials bounded by degree five; no truncation of the degree-five coefficients',F[0][5].str(6),F[1][5].str(8))
if __name__=='__main__':run()
