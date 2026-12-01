#!/usr/bin/env python3
"""Complete fixed-clock gates for the actual on-mask proper-clean cut."""
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from sys import argv

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
Dfixed=(1,-27,225,-825,1485,-1287,429)
for prime in (1237,202751,202987):
    p=prime
    assert p>41 and all(p%i for i in range(2,isqrt(p)+1))
    def inv(x):return pow(x%p,-1,p)
    def trim(f):
        f=list(f)
        while f and f[-1]%p==0:f.pop()
        return f
    def scale(a,f):return [a*x%p for x in f]
    def add(*fs):
        return [sum(f[i] for f in fs if i<len(f))%p for i in range(max(map(len,fs)))]
    def mul(f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):r[i+j]=(r[i+j]+x*y)%p
        return r
    def ev(f,x):
        r=0
        for a in reversed(f):r=(x*r+a)%p
        return r
    def Ip(f):return [0]+[a*inv(i+1)%p for i,a in enumerate(f)]
    def hull(rs):
        h=[1]
        for r in rs:h=mul(h,[-r,1])
        return h
    def lag(rs,r):
        h=hull(x for x in rs if x!=r)
        return scale(inv(ev(h,r)),h)
    def solve(rows, rhs):
        a=[[x%p for x in row]+[y%p] for row,y in zip(rows,rhs)]
        n=len(a)
        for j in range(n):
            i=next(i for i in range(j,n) if a[i][j]!=0)
            a[j],a[i]=a[i],a[j]
            a[j]=scale(inv(a[j][j]),a[j])
            for i in range(n):
                if i!=j:a[i]=add(a[i],scale(-a[i][j],a[j]))
        return [r[-1] for r in a]
    def interp(xs,ys):
        if direct:
            return solve([[pow(x,j,p) for j in range(len(xs))] for x in xs],ys)
        return add(*(scale(y,lag(xs,x)) for x,y in zip(xs,ys)))
    def rem(f,g):
        r=trim(f);g=trim(g)
        while len(r)>=len(g):
            r=trim(add(r,[0]*(len(r)-len(g))+scale(-r[-1]*inv(g[-1]),g)))
        return r
    def gcd(f,g):
        f=trim(f);g=trim(g)
        while g:f,g=g,rem(f,g)
        return scale(inv(f[-1]),f)
    def rank(cols,n):
        a=[[col[i] if i<len(col) else 0 for col in cols] for i in range(n)]
        r=0
        for j in range(len(cols)):
            k=next((k for k in range(r,n) if a[k][j]!=0),None)
            if k is None:continue
            a[r],a[k]=a[k],a[r]; an=scale(inv(a[r][j]),a[r])
            for k in range(r+1,n):a[k]=add(a[k],scale(-a[k][j],an))
            r+=1
            if r==n:break
        return r
    def det(rows):
        a=[r[:] for r in rows]
        s=1;n=len(a)
        for j in range(n):
            i=next((i for i in range(j,n) if a[i][j]%p!=0),None)
            if i is None:return 0
            if i!=j:s=-s;a[j],a[i]=a[i],a[j]
            z=a[j][j]%p
            s=s*z%p
            for i in range(j+1,n):a[i]=add(a[i],scale(-a[i][j]*inv(z),a[j]))
        return s%p
    def compound(F,U):
        M=[[0]*4 for _ in range(4)]
        for i in range(3):M[i+1][i]=1
        for i in range(4):M[i][3]=-F[i]*inv(F[4])%p
        pairs=tuple(combinations(range(4),2))
        if direct:
            es=[[int(i==j) for i in range(4)] for j in range(4)]
            cols=[[M[i][j] for i in range(4)] for j in range(4)]
            def wedge(x,y):return [(x[a]*y[b]-x[b]*y[a])%p for a,b in pairs]
            cs=[add(scale(U[2],wedge(es[c],es[d])),
                    scale(-U[1],add(wedge(cols[c],es[d]),wedge(es[c],cols[d]))),
                    scale(U[0],wedge(cols[c],cols[d]))) for c,d in pairs]
            return det([list(a) for a in zip(*cs)])
        mat=[]
        for a,b in pairs:
            row=[]
            for c,d in pairs:
                m1=M[a][c]*(b==d)-M[b][c]*(a==d)+(a==c)*M[b][d]-(b==c)*M[a][d]
                m2=M[a][c]*M[b][d]-M[b][c]*M[a][d]
                row.append(((a==c and b==d)*U[2]-m1*U[1]+m2*U[0])%p)
            mat.append(row)
        return det(mat)

    roots=tuple(a for a in range(p) if ev(Dfixed,a)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots and {(1-a)%p for a in roots}==set(roots)
    assert scale(429,hull(roots))==list(scale(1,Dfixed))
    nodes=(0,)+roots+(1,)
    if direct:
        bs=solve([[pow(x,i,p) for x in nodes] for i in range(len(nodes))],
                 [inv(i+1) for i in range(len(nodes))])
        weights=dict(zip(nodes,bs))
    else:
        weights={r:ev(Ip(lag(nodes,r)),1) for r in nodes}
    H=sha256()
    products=[1]*5
    for a in roots:
        rs=tuple(d for d in roots if d!=a)
        P=hull(rs);T=Ip([0]+P)
        I=Ip(mul([1,-1],P))
        S=[ev(I,1)]+scale(-1,I[1:])
        Ts=[ev(T,d) for d in rs]
        Ss=[ev(S,d) for d in rs]
        DPs=[ev([i*c%p for i,c in enumerate(P) if i],d) for d in rs]
        if direct:assert DPs==[prod(d-r for r in rs if r!=d)%p for d in rs]
        fv=[-weights[d]*dp*t*s%p for d,dp,t,s in zip(rs,DPs,Ts,Ss)]
        F=interp(rs,fv)
        assert all([ev(T,a),ev(P,a),ev(P,0),F[4]]+Ts+Ss+DPs+fv)
        allP=[]
        W=[t*inv(f)%p for t,f in zip(Ts,fv)]
        for k in range(3):
            vals=[w*pow(d,k,p)%p for d,w in zip(rs,W)]
            if direct:
                allP.append(interp((0,a)+rs,[0,0]+vals))
            else:
                Q=interp(rs,[val*inv(d*(d-a))%p for d,val in zip(rs,vals)])
                allP.append(mul([0,-a,1],Q))
        U=[poly[6] for poly in allP]
        D5=(allP[0][5]*U[1]-allP[1][5]*U[0])%p
        C2=compound(F,U)
        assert D5!=0 and C2!=0
        den=[-U[1]%p,U[0]]
        num=[-U[2]%p,U[1]]
        # b(x;t) values of the synthetic quotient by x-t.
        def synth(x):
            return [ev(F[i+1:],x) for i in range(4)]
        ell=[lag(rs,r) for r in rs]
        if direct:
            def branch(t):
                vals=[(ev(den,t)*d-ev(num,t))*(d-t)*w%p for d,w in zip(rs,W)]
                P0=interp((0,a)+rs,[0,0]+vals)
                assert P0[6]==0
                R=Ip(P0[:6])
                V=interp(rs,[ev(synth(d),t)*ev(R,d)*inv(tt)%p for d,tt in zip(rs,Ts)])
                return V[3],V[4]
            ts=tuple(range(7,13))
            es=list(zip(*(branch(t) for t in ts)))
            E=[interp(ts,row) for row in es]
            for t in (0,1,13,14,15):
                assert tuple(ev(g,t) for g in E)==branch(t)
        else:
            # The symbolic degree-two anchored p_* uses three computed base columns:
            # (den*d-num)*(d-t)=den*d²-(t*den+num)*d+t*num.
            B=[mul([0,1],num),scale(-1,add(mul([0,1],den),num)),den]
            Xcoeff=[add(*(scale(allP[i][k],B[i]) for i in range(3))) for k in range(7)]
            assert Xcoeff[6]==[0,0,0]
            E=[[0],[0]]
            for d,Td,ld in zip(rs,Ts,ell):
                Jd=add(*(scale(pow(d,k+1,p)*inv(k+1),Xcoeff[k]) for k in range(6)))
                vd=scale(inv(Td),mul(synth(d),Jd))
                E=[add(e,scale(ld[k],vd)) for k,e in zip((3,4),E)]
        E=[list(e)+[0]*(6-len(e)) for e in E]
        colcount=[]
        for pols in ([den],E):
            if direct:
                cols=[rem([0]*i+f,F) for f in pols for i in range(4)]
                assert rank(cols,4)==4
            else:
                g=F
                for h in pols:g=gcd(g,h)
                assert g==[1]
            colcount.append(len(pols))
        products=[u*v%p for u,v in zip(products,(ev(T,a),F[4],D5,C2,prod(fv)%p))]
        H.update((repr((a,tuple(weights[x] for x in nodes),tuple(P),tuple(T),tuple(S),
                        tuple(F),tuple(tuple(f) for f in allP),D5,C2,
                        tuple(den),tuple(tuple(e) for e in E),tuple(colcount)))+"\n").encode())
    print(p,"six omitted choices, both 5/6 chronology and L placements; products",products,"sha256",H.hexdigest())
