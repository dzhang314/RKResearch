#!/usr/bin/env python3
"""Complete characteristic-nineteen projective screen, including the J5 tangent."""
from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import comb,lcm,prod
from os import environ,pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly


BASE="dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-residue-seventeen"


def checked_base():
    here=Path(__file__).resolve().parent
    pin={n:s for n,s in (line.split("\t") for line in
                        (here/"PINNED.tsv").read_text().splitlines()[1:])}[BASE]
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folder=next(r/BASE for r in roots if (r/BASE/"SHA256SUMS").is_file() and
                sha256((r/BASE/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    data=(folder/"replay.py").read_bytes()
    want=next(v for v,n in (line.split(maxsplit=1)
                            for line in (folder/"SHA256SUMS").read_text().splitlines())
              if n=="replay.py")
    assert sha256(data).hexdigest()==want
    return data.decode()


def boundary(data):
    changes=(
        ("""    for pars in product(range(p),repeat=len(base)-1):
        h=[lead*(a+sum(t*b for t,b in zip(pars,bs)))%p for a,*bs in zip(*base)]
        assert h[-1]==1""",
         """    cells=[(1,t,u) for t in range(p) for u in range(p)]+[(0,1,t) for t in range(p)]
    for pars in cells:
        h=[sum(t*b for t,b in zip(pars,bs))%p for bs in zip(*base[1:])]
        while h[-1]==0:
            h.pop()
        sc=pow(h[-1],-1,p)
        h=[sc*a%p for a in h]
        assert h[-1]==1 and len(h) in (7,8)"""),
        ("        repeats+=len(roots)<8","        repeats+=len(roots)<len(h)-1"),
        ("                fs=[zero]*8","                fs=[zero]*(len(h)-1)"),
        ("                for j in range(6,-1,-1):","                for j in range(len(h)-3,-1,-1):"),
        ("    n=p**(len(base)-1)","    n=len(cells)"),
        ("{n} coefficient residues;","{n} non-J5 projective boundary residues;"))
    for a,b in changes:
        assert data.count(a)==1,a
        data=data.replace(a,b)
    ns={"__name__":"pinned_boundary_engine"}
    exec(compile(data,BASE,"exec"),ns)
    return ns["census"]


def exact_base_identity(jac):
    from fractions import Fraction as Q
    f=jac(5)
    lhs=[0,0]+[77*Q(a,j+2) for j,a in enumerate(f)]
    for j,a in enumerate(jac(4),1):
        lhs[j]+=6*a
    for j in range(len(lhs)-1,4,-1):
        q=lhs[j]/f[-1]
        for i,a in enumerate(f):
            lhs[j-5+i]-=q*a
    assert all(a==0 for a in lhs)
    print("Exact J5 primitive identity checked at its roots.")


def tangent(direct,jac):
    p=19
    J5=jac(5)
    ff=nmod_poly(J5,p).factor()[1]
    assert sorted((q.degree(),e) for q,e in ff)==[(1,1),(4,1)]
    m=lcm(*(g.degree() for g,e in ff))
    F=fq_default_ctx(p,m,"z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    zero,one=F(0),F(1)
    fac=R(J5).factor()[1]
    assert len(fac)==5 and all(g.degree()==1 and e==1 for g,e in fac)
    roots=sorted((-g[0]/g[1] for g,e in fac),key=lambda x:tuple(x.to_list()))
    assert all(r!=0 for r in roots)

    class D:
        def __init__(self,a,b=0):
            self.a=F(a) if isinstance(a,int) else a
            self.b=F(b) if isinstance(b,int) else b
        def __add__(self,y):
            y=coerce(y)
            return D(self.a+y.a,self.b+y.b)
        __radd__=__add__
        def __neg__(self):
            return D(-self.a,-self.b)
        def __sub__(self,y):
            return self+-coerce(y)
        def __rsub__(self,y):
            return coerce(y)+-self
        def __mul__(self,y):
            y=coerce(y)
            return D(self.a*y.a,self.b*y.a+self.a*y.b)
        __rmul__=__mul__
        def inv(self):
            assert self.a!=0
            return D(one/self.a,-self.b/(self.a*self.a))
        def __truediv__(self,y):
            return self*coerce(y).inv()
        def __rtruediv__(self,y):
            return coerce(y)*self.inv()

    def coerce(y):
        return y if isinstance(y,D) else D(y)

    def val(f,r):
        a=0
        for c in reversed(f):
            a=a*r+c
        return a

    def mul(f,g):
        h=[D(0)]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                h[i+j]=h[i+j]+a*b
        return h

    def scaled_v(h,rs):
        ans=[]
        for r in rs:
            q=[D(0)]*(len(h)-1)
            q[-1]=h[-1]
            for i in range(len(q)-2,-1,-1):
                q[i]=h[i+1]+r*q[i+1]
            a=h[0]+r*q[0]
            assert a.a==0 and a.b==0
            den=sum(x/(j+2) for j,x in enumerate(q))
            ans.append(r/den)
        return ans

    def jets(nodes,r):
        out=[]
        for a in nodes:
            other=(D(0),)+tuple(s for s in nodes if s is not a)
            if direct:
                L=[D(1)]
                for s in other:
                    w=1/(a-s)
                    L=mul(L,[-s*w,w])
                dif=lambda g:[j*c for j,c in enumerate(g) if j]
                dl=val(dif(L),a)
                LL=mul(L,L)
                J=mul(LL,[1+2*a*dl,-2*dl])
                M=mul(LL,[a,D(-1)])
                out.append((val(dif(J),r),val(J,r),val(dif(M),r),val(M,r)))
            else:
                l=prod((r-s)/(a-s) for s in other)
                U=sum(1/(r-s) for s in other)
                A=sum(1/(a-s) for s in other)
                V=1-2*(r-a)*A
                out.append((2*l*l*(U*V-A),l*l*V,-l*l*(1+2*(r-a)*U),-l*l*(r-a)))
        return tuple(zip(*out))

    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    roles=[(i,j,k,l) for i,j,k,l in permutations(range(5),4) if i<j]
    assert len(roles)==60
    rates=[[] for r in roles]
    base=[]
    der=[j*z for j,z in enumerate(J5) if j]
    for n in (6,7,8):
        q=jac(n)+[0]*(8-n)
        f=[D(a,b) for a,b in zip(J5+[0]*3,q)]
        rs=[D(r,-val(q,r)/val(der,r)) for r in roots]
        vg=scaled_v(f,rs)
        for idx,(i,j,k,l) in enumerate(roles):
            a,t,d,e=(rs[u] for u in (i,j,k,l))
            fs,Js,ms,Jms=jets((a,t,d),e)
            vv=[vg[u] for u in (i,j,k)]
            W=dot(vv,fs)
            N=dot(vv,Js)-vg[l]
            assert W.a==0 and N.a==0
            rates[idx].append((W.b,N.b))
            if n!=6:
                continue
            aa,tt,dd,ee=(r.a for r in (a,t,d,e))
            P=(dd*(dd-aa)*(dd-tt))**2
            B=2*P*(one/dd+one/(dd-aa)+one/(dd-tt))
            assert B!=0
            tf,tj,_,_=jets((a,t),d)
            data=[]
            fs,Js,ms,Jms=[[u.a for u in xs] for xs in (fs,Js,ms,Jms)]
            for j0 in range(2):
                if direct:
                    h=(one if j0==0 else zero,one if j0==1 else zero,
                       tj[j0].a-(P/B)*tf[j0].a)
                else:
                    h=(B if j0==0 else zero,B if j0==1 else zero,
                       B*tj[j0].a-P*tf[j0].a)
                hh=[(r-ee)*z for r,z in zip((aa,tt,dd),h)]
                data.append((dot(hh,fs),dot(hh,Js),dot(h,ms),dot(h,Js),dot(h,fs),dot(h,Jms)))
            base.append((B,data))

    directions=[(1,u,v) for u in range(p) for v in range(p)]+[(0,1,u) for u in range(p)]+[(0,0,1)]
    assert len(directions)==381
    signature=sha256()
    trials=0
    for d in directions:
        for i,(xs,(B,c)) in enumerate(zip(rates,base)):
            W=sum(v*b for v,(b,k) in zip(d,xs))
            N=sum(v*k for v,(b,k) in zip(d,xs))
            if W==0:
                continue
            rows=[]
            for a,b,p0,Jf,ph,Jp in c:
                if direct:
                    z=N/W
                    he=Jf-z*ph
                    rows.append((z*a-b,z*(p0+he)-Jp))
                else:
                    rows.append((N*a-W*b,N*(W*(p0+Jf)-N*ph)-W*W*Jp))
            g=rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
            trials+=1
            if g!=0:
                if not direct:
                    g=g/(B*B*W**3)
                signature.update(repr((d,roles[i],g.to_list())).encode()+b"\n")
                break
        else:
            raise AssertionError((d,"no nonzero first-order witness"))
    print(f"19: all {len(directions)} J5 tangent directions pass in {trials} roles.")
    print(f"19: normalized tangent witness digest {signature.hexdigest()}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    data=checked_base()
    ns={"__name__":"pinned_affine_engine"}
    exec(compile(data,BASE,"exec"),ns)
    ns["census"](19,True,direct)
    boundary(data)(19,True,direct)
    exact_base_identity(ns["jac"])
    tangent(direct,ns["jac"])
