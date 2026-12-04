from actualone import *
from itertools import combinations

def terminal(h):
    g=h['g']; z=g['z']; D=g['D']; p=g['pc']; H=g['Ms3']; N=g['N3']; E=g['E']
    cs=[hull(z[:j]+z[j+1:]) for j in range(4)]
    def forms(lv):
        C=inter(z,[a*w for a,w in zip(D,lv)])
        pi=add(C,p,-pp(C,O)/nz(pp(p,O)))
        mu=[sum((n*w*t**j for n,w,t in zip(N,lv,z)),Z) for j in range(4)]
        lam=[E(pi,H,[Z]*j+[O]) for j in range(4)]
        return mu,lam
    nu=[sum((n*t**j for n,t in zip(N,z)),Z) for j in range(4)]
    rr=[forms([c[j] for c in cs]) for j in range(4)]
    mu=[[r[0][j] for r in rr] for j in range(4)]
    la=[[r[1][j] for r in rr] for j in range(4)]; F=[]
    for ix in combinations(range(4),3):
        cp=[Z]*7
        for k in range(3):
            i,j,l=[ix[(k+t)%3] for t in range(3)]
            cp=add(cp,add(mul(mu[j],la[l]),mul(mu[l],la[j]),-1),nu[i])
        check([cp[6]],'1e-105'); F.append(cp[:6])
    for v in (A('-.6'),A('1.2')):
        q,r=forms([pp(c,v) for c in cs])
        for ix,f in zip(combinations(range(4),3),F):
            check([pp(f,v)-determinant([[row[i] for i in ix]for row in (nu,q,r)])],'1e-109')
    def syl(f,k):
        return nz(M([[Z]*j+p+[Z]*(4-j) for p in (f,k) for j in range(5)]).det())
    print('stage-14 obstruction independent of the entire six-rough suffix; first quintic and next 3 padded resultants',*[syl(F[0],ff).str(10) for ff in F[1:]])

if __name__=='__main__':
    from exactinlet import verify_inlet
    verify_inlet();h=actual();terminal(h['H']);original(h,12)
