#!/usr/bin/env python3
"""Independent literal signed matrices and unaltered-edge graph retimings."""
from fractions import Fraction as F
from itertools import product,permutations
from random import Random

def mv(a,x):return [sum(u*v for u,v in zip(row,x)) for row in a]
def diag(x,y):return [u*v for u,v in zip(x,y)]
def lin(*pairs):return [sum(k*v[i] for k,v in pairs) for i in range(len(pairs[0][1]))]
def det4(cols):
    out=0
    for p in permutations(range(4)):
        v=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        for i,j in enumerate(p):v*=cols[j][i]
        out+=v
    return out

def physical():
    rng=Random(20260917);ok=cancel=silent=missing=spike=bad=0
    for j in range(1700):
        nz=lambda:F(rng.choice((-3,-2,-1,1,2,3)))
        g,zu,zv,zz,ut=nz(),nz(),nz(),nz(),nz()
        vt=nz()
        if vt==ut:vt=-ut
        q,r=F(rng.randrange(-2,3)),F(rng.randrange(-2,3))
        if not(q or r):continue
        zs=F((j%3)-1);zt=F((j%5)-2); f0=F(0)
        T=q*ut*zu+r*vt*zv
        Q=q*ut**2*zu+r*vt**2*zv
        if not T:
            assert Q;cancel+=1;continue
        hs=2*Q/T;ht=3*hs/2+(j%2)
        b=[zz,zu,zv,zs,zt,F(2)]
        f=[f0,ut,vt,hs,ht]
        m=[[F(0) for _ in b] for _ in b]
        m[1][0]=ut*zu/zz;m[2][0]=vt*zv/zz
        m[3][1:3]=[q,r];m[3][0]=(hs*zs-q*zu-r*zv)/zz
        feed=nz();m[4][1:4]=[nz(),nz(),feed]
        m[4][0]=(ht*zt-sum(a*b[i] for i,a in enumerate(m[4][1:4],1)))/zz
        for i,h in enumerate(f):m[5][i]=1-2*g-h-sum(m[j][i] for j in range(5))
        A=[list(row) for row in zip(*m)]
        for i in range(6):A[i][i]+=g
        orig=[row[::-1] for row in A[::-1]]
        assert all(orig[i][j]==0 for i in range(6) for j in range(i+1,6))
        y=[1-x for x in reversed(mv(orig,[1]*6))];h=[v-g for v in y]
        assert h[:5]==f
        # All row and clock actions below come from the literal chronological matrix.
        D=lambda x:list(reversed(mv(list(zip(*orig)),list(reversed(x)))))
        M=lambda x:lin((1,D(x)),(-g,x))
        H=lambda x:diag(h,x)
        Y=lambda x:diag(y,x)
        assert M(b)[:5]==H(b)[:5] and M(M(b))[3]==T
        cube=lin((2,M(H(H(b)))),(-1,M(M(H(b)))),(-1,H(M(H(b)))))
        assert cube[:4]==[0]*4
        vol=lambda x:lin((1,Y(D(x))),(-1,D(Y(x))),(-1,D(D(x))))
        piv=[b,H(b),lin((1,H(H(b))),(-ut,H(b))),M(M(b))]
        assert det4(piv)==zz*ut*zu*(vt-ut)*vt*zv*T
        assert det4([vol(v) for v in piv])==(-g*g)**4*det4(piv)!=0
        quart=lin((2,M(H(M(M(b))))),(-1,M(M(H(M(b))))),(-1,H(M(M(M(b))))))
        assert quart[:4]==[0]*4 and quart[4]==feed*T*(3*hs/2-ht)
        assert (quart[4]==0)==(2*ht==3*hs)
        ok+=1;silent+=int(zt==0 or zs==0);missing+=int(q==0 or r==0);spike+=int(hs==0);bad+=int(quart[4]!=0)
    assert min(ok,cancel,silent,missing,spike,bad)>0
    print('literal signed twin windows:',ok,'zero-sum incompatible pairs:',cancel,'silent carrier/receiver:',silent)
    print('one absent donor tap:',missing,'zero carrier shift:',spike,'off-law quartic witnesses:',bad)

def graph():
    rng=Random(3035400712);n=0
    for second in (5,6):
        levels=[r for r in range(8) for _ in range(1+(r in (4,second)))]
        layers=[[i for i,x in enumerate(levels) if x==r] for r in range(8)]
        for j in range(400):
            front=layers[4][::(-1)**(j%2)]; pair=layers[second][::(-1)**((j//2)%2)]
            first,spare=front
            if second==5:
                k,moved=pair; u=layers[6][0]
            else:
                k=layers[5][0];u,moved=pair
            veto={(spare,k)}|({(moved,u)} if second==5 else set())
            N={(a,b) for a in range(10) for b in range(10) if levels[a]<levels[b] and (a,b) not in veto and rng.randrange(3)==0}
            for r in range(1,8):
                for b in layers[r]:
                    ok=[a for a in layers[r-1] if (a,b) not in veto]
                    N.add((rng.choice(ok),b))
            for a in range(9):N.add((a,9))
            longest=[]
            for b in range(10):longest.append(max((longest[a]+1 for a,i in N if i==b),default=0))
            assert longest==levels
            new=levels[:]
            if second==5:
                new[moved]=6
                assert all(new[a]<new[b] for a,b in N)
                assert [i for i in range(10) if new[i]==5]==[k]
            new[spare]=5
            assert all(new[a]<new[b] for a,b in N)
            assert [new.count(k) for k in range(5)]==[1]*5
            n+=1
    print('original seven-height graphs retained all edges under both retimings:',n)

if __name__=='__main__':
    physical();graph()
