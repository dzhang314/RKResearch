"""Optional true reverse-span corroboration on the original pinned R6 raw bank."""
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-one-stage-mixing"))
from literal import PLACES, TRACE_SHA, certify_base, load, split
from orbit import det, extend

def run(data,tr):
    certify_base(data)
    for p,v,s in PLACES:
        at=split(data,p,v,s)
        A=[[at(a) for a in row] for row in tr["reverse"][:6]]
        c=[sum(row)%p for row in A]
        e=lambda k,n:[int(i==k) for i in range(n)]
        dt=lambda a,b:sum(x*y for x,y in zip(a,b))%p
        inv2=pow(2,-1,p)
        d=[(dt(row,c)-x*x*inv2)%p for row,x in zip(A,c,strict=True)]
        M=[[(x**k)%p for k in range(4)]+[a,x*a%p] for x,a in zip(c,d,strict=True)]
        u=det(M,p)
        assert u
        M=[row+e(i,6) for i,row in enumerate(M)]
        for j in range(6):
            k=next(k for k in range(j,6) if M[k][j])
            M[j],M[k]=M[k],M[j]
            q=pow(M[j][j],-1,p)
            M[j]=[q*a%p for a in M[j]]
            for i in range(6):
                if i!=j:
                    q=M[i][j]
                    M[i]=[(a-q*b)%p for a,b in zip(M[i],M[j],strict=True)]
        D=[row[6:] for row in M[:4]]
        ev=lambda f,x:sum(a*pow(x,i,p) for i,a in enumerate(f))%p
        assert [ev(q,0) for q in zip(*D)]==e(0,6)
        assert [ev(q,1) for q in zip(*D)]==e(4,6)
        r=c[5]
        P1=[0,0,1,(-2)%p,1]
        P2=[0,-r*inv2%p,(1+3*r)*inv2%p,-(3*inv2+r)%p,1]
        pad=lambda f,n:list(f)+[0]*(n-len(f))
        def decoded(a):
            return [dt(r,a) for r in D]
        def rm(p0,a,n):
            return [(u-v)%p for u,v in zip(pad(p0,n),pad(decoded(a),n),strict=True)]
        @cache
        def word(w):
            if not w:
                return ([1]*6,[1])
            a,q=word(w[1:])
            if w[0]=="L":
                return [dt(row,a) for row in A],[0]+[f*pow(i+1,-1,p)%p for i,f in enumerate(q)]
            return ([(1-x)*u%p for x,u in zip(c,a,strict=True)],
                    [(f-g)%p for f,g in zip(q+[0],[0]+q,strict=True)])
        fs=[""]
        for j in range(4):
            assert all(not any(rm(w0,z0,4)) for z0,w0 in map(word,fs))
            fs=[q+w for w in fs for q in "LX"]
        b0,b1={},{}
        h0,h1=[],[]
        e0,e1=[],[]
        for w in fs:
            z,q=word(w)
            a=rm(q,z,5)
            xx,qq=word("X"+w)
            ax=rm(qq,xx,6)
            zz,qq=word("L"+w)
            az=rm(qq,zz,6)
            assert ev(a,0)==ev(a,1)==ev(ax,0)==ev(ax,1)==0
            assert ev(az,0)==0 and ev(az,1)==sum(t*pow(k+1,-1,p) for k,t in enumerate(a))%p
            if extend(b0,a,p):
                h0.append(w);e0.append(a)
            if extend(b1,pad(a,6),p):
                h1.append(w);e1.append(pad(a,6))
            if extend(b1,ax,p):
                h1.append("X"+w);e1.append(ax)
        assert len(b0)==2 and len(b1)==4
        assert h0==["LLLL","XLLL"] and h1==["LLLL","XLLLL","XLLL","XXLLL"]
        assert det([[a[i] for i in (1,4)] for a in e0],p)
        assert det([[a[i] for i in range(1,5)] for a in e1],p)
        assert not extend(b0,P1,p) and not extend(b0,P2,p)
        print((p,v,s),"true decoder det",u,"actual fourth span",h0,"true fourth/clock-prefixed span",h1)

if __name__=="__main__":
    run(load(Path(sys.argv[1])),load(Path(sys.argv[2]),TRACE_SHA))
