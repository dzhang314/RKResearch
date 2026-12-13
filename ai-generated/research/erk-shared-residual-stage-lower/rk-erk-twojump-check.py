"""Independent necessary-jet checks for the candidate lemma, no ODE elimination for rows 4–5.
For c0 ≠ 0 normalize c0=1 by changing t; f(h)=h+a/b can be scaled, f6 remains free.
When f1 or f2 is nonzero, k=1..5, (k-lambda)f_k=f_{k-1} forces f5≠0.
So normalize f5=1. For arbitrary f6 and lambda, enumerate all possible next abscissae.
Relax the constant h-shift independently at each new stage, hence tests are necessary only.
"""
from itertools import product
def null(M,n,p):
    a=[row[:] for row in M]; lead=[]
    for i in range(n):
        r=len(lead)
        cand=next((j for j in range(r,len(a)) if a[j][i]%p),None)
        if cand is None: continue
        a[r],a[cand]=a[cand],a[r]
        inv=pow(a[r][i],-1,p)
        a[r]=[(inv*t)%p for t in a[r]]
        for k in range(len(a)):
            if k!=r and a[k][i]%p:
                a[k]=[(b-a[k][i]*d)%p for b,d in zip(a[k],a[r])]
        lead.append(i)
    return [[(1 if k==j else -a[lead.index(k)][j]%p if k in lead else 0) for k in range(n)] for j in range(n) if j not in lead]
def indep(B,p):
    return not null([list(q) for q in zip(*B)],len(B),p)
def can_extend(B,f,x,p):
    # M = s + sum z_j t B_j; M'-x M = U(f-delta), independent of s in grades 1..5.
    eq=[[(k+1)*b[k]-x*b[k-1] for b in B]+[-f[k]] for k in range(1,6)]
    def meas(z): return [0]+[sum(z[j]*b[k-1] for j,b in enumerate(B))%p for k in range(1,7)]
    vs=null(eq,len(B)+1,p)
    if x==0 and all(z[-1]==0 for z in vs):
        vs=null(eq+[[b[0] for b in B]+[0]],len(B)+1,p)
    extra=[]
    for z in vs:
        m=meas(z)
        if indep(B+extra+[m],p): extra.append(m)
    return extra
def check(p):
    case4=case5=n=0; roots=set()
    for lam,v in product(range(p), repeat=2):
        f=[0]*5+[1,v]
        for i in range(5,0,-1):f[i-1]=(i-lam)*f[i]%p
        if f[1]==f[2]==0: continue
        B=[[1]+[0]*6,f,[0]+f[:6]]
        if not indep(B,p):continue
        for x in range(p):
            n+=1
            a=can_extend(B,f,x,p)
            if not a:continue
            roots.add((lam,x))
            case4+=1
            assert len(a)==1
            for y in range(p):
                if can_extend(B+a,f,y,p): case5+=1; print('possible',p,lam,v,x,y)
    print('p',p, 'fourth tests',n,'passed',case4,'(lambda,x4)',roots,'fifth tests',case4*p,'passed',case5)
    assert not case5
if __name__=='__main__':
    for p in (13,17,19,23):check(p)
