"""Regular/singular seventh-row systems without an unguarded pivot."""
from old_bank import *
from collections import Counter
from itertools import permutations

def form(c,d,x,ps):
    A=[[O]*len(c),minus(powv(c,2),scale(c,ev(ps[0],x))),
       minus(d,scale(c,ev(ps[1],x))),
       minus(cp(c,d),scale(c,ev(ps[2],x))),
       minus(powv(c,3),scale(c,ev(ps[3],x)))]
    B=[x,x**3/3-ev(ps[0],x)*x*x/2,-ev(ps[1],x)*x*x/2,
       -ev(ps[2],x)*x*x/2,x**4/4-ev(ps[3],x)*x*x/2]
    return A,B
def fibers(A,B,n):
    S,I=elim([r+[z]for r,z in zip(A,B,strict=True)],n+1)
    if n in I:return None
    t=zer(n)
    for row,i in zip(S,I):t[i]=row[-1]
    K0=[]
    for j in range(n):
        if j in I:continue
        v=e(j,n)
        for row,i in zip(S,I):v[i]=-row[j]
        K0.append(v)
    assert all(dt(row,t)==z for row,z in zip(A,B))
    assert all(not dt(row,v)for row in A for v in K0)
    return t,K0
def row7(a,b,r,u,data,A6):
    _,c,d,ps,cert=data
    nd=dt(A6,c)-r*r/2
    pp=lambda x:(x-a)*(x-b)*(x-1)
    dd=lambda x:ev(cert[:3],x)
    G6=pp(r)*nd
    R6=dt(A6,powv(c,4))-r**5/5-dd(r)*nd-cert[3]*dt(A6,cp(powv(c,2),d))
    c=c+[r];d=d+[nd]
    M,B=form(c,d,u,ps)
    R=minus(minus(powv(c,4),scale(c,dd(u))),scale(cp(powv(c,2),d),cert[3]))
    Rc=u**5/5-dd(u)*u*u/2
    coef=minus(scale(R,G6),scale(c,R6*pp(u)))
    rhs=G6*Rc-R6*pp(u)*u*u/2
    return c,d,M,B,coef,rhs
def lifted(c,d,du,variation,l):
    if not variation:
        return first(c,d+[du],l)[0]
    # The seven weights and eta=b7*d7 obey the same three actual defect moments.
    a=[powv(c,k)+[Z,l**(k+1)/(k+1)]for k in range(5)]
    a.extend(cp(powv(c,k)[:6],d)+[Z,c[6]**k,Z]for k in range(3))
    W,J=elim(a,9)
    if 8 in J:return False
    if 6 not in J:return True
    w=W[J.index(6)]
    if w[8] or any(w[j]for j in range(8)if j not in J):return True
    _,I=elim(a+[e(7,9)],9)
    return 8 not in I
def run():
    counts=Counter();hits=[]
    for ia,ib in permutations((1,2,4,5),2):
        a,b=mesh[ia],mesh[ib]
        data=wrap(a,b);assert data is not None
        R,c,d,pf,cert=data
        for ir,r in enumerate(mesh):
            M,B=form(c,d,r,pf)
            S=fibers(M,B,5)
            if not S:
                assert r!=O
                counts['row6 Delta inconsistent']+=1
                continue
            R6,KR6=S
            if KR6:
                assert r==O and len(KR6)==1
                counts['row6 one compatible']+=1
                for iu,u in enumerate(mesh):
                    for il,l in enumerate(mesh[1:6],1):
                        if u in [Z,a,b,O]:
                            v=ev(intp(nodal([Z,a,b,O])),l)
                            counts['row6 one four-site tests']+=1
                        else:
                            w=cardinal([Z,a,b,O,u],l)
                            v=d[1]*w[1]*(a-1)*(a-u)+d[2]*w[2]*(b-1)*(b-u)
                            counts['row6 one five-site tests']+=1
                        assert v,(ia,ib,iu,il)
                continue
            counts['row6 regular']+=1
            for iu,u in enumerate(mesh):
                newc,newd,M,B,g,v=row7(a,b,r,u,data,R6)
                r0=ker_rank([row[:5]for row in M],5)
                branch='u regular' if r0==5 else 'u one' if u==O else 'u Delta'
                counts[branch,'considered']+=1
                assert r0 in (4,5)
                P=fibers(M+[g],B+[v],6)
                if not P:
                    counts[branch,'inconsistent']+=1
                    continue
                R7,K7=P
                counts[branch,'dimension',len(K7)]+=1
                du=dt(R7,newc)-u*u/2
                vary=any(dt(k,newc)for k in K7)
                counts[branch,'varying d7' if vary else 'fixed d7']+=1
                for il,l in enumerate(mesh[1:6],1):
                    ok=lifted(newc+[u],newd,du,vary,l)
                    counts[branch,'first pass' if ok else 'first veto']+=1
                    if ok:hits.append((ia,ib,ir,iu,il,len(K7),vary))
        print('checked old seed labels',ia,ib,'survivors',len(hits),flush=True)
    print('all exact first+fifth survivors:',hits)
    for q,n in sorted(counts.items(),key=lambda e:str(e[0])):print(q,n)
    assert not hits and counts=={
      'row6 Delta inconsistent':4,'row6 one compatible':12,
      'row6 one four-site tests':240,'row6 one five-site tests':180,'row6 regular':68,
      ('u Delta','considered'):20,('u Delta','inconsistent'):20,
      ('u one','considered'):68,('u one','dimension',1):32,('u one','dimension',2):36,
      ('u one','first veto'):340,('u one','varying d7'):68,
      ('u regular','considered'):388,('u regular','dimension',0):152,
      ('u regular','dimension',1):236,('u regular','first veto'):1940,
      ('u regular','fixed d7'):356,('u regular','varying d7'):32}
    print('PASS: complete rank-two extension scope; no seventh row survives')
if __name__=='__main__':run()
